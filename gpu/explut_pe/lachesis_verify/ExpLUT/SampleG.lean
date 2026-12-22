import ExpLUT.Division
import ExpLUT.Lookup
import ExpLUT.ScaledRoot
import ExpLUT.SamplerStep

namespace ExpLUT
open Lachesis
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-! Successful SampleG paths. Each operation refers to a separately compiled
    scalar probe. The CDT constructor and mass evaluations are external inputs.
    There is no claim about the law of the supplied words or failure paths. -/

inductive GOp where
  | plus (x y : Int)
  | times (x y : Int)
  | divide (x y : Int)
  | root (x : Int)

def GOp.args : GOp → Int × Int
  | .plus x y | .times x y | .divide x y => (x,y)
  | .root x => (x,0)

def GOp.eval : GOp → Int
  | .plus x y => x+y
  | .times x y => (x*y).tdiv B
  | .divide x y => (x*B).tdiv y
  | .root x => Nat.sqrt (x.natAbs * B)

def GOp.OK (o : GOp) : Prop :=
  o.args.1.natAbs < B*B ∧ o.args.2.natAbs < B*B ∧ o.eval.natAbs < B*B ∧
    match o with
    | .divide _ y => y ≠ 0
    | .root x => 0 ≤ x
    | _ => True

def GOp.Probe (o : GOp) : Prop :=
  let a := o.args.1.natAbs / B
  let b := o.args.1.natAbs % B
  let c := o.args.2.natAbs / B
  let d := o.args.2.natAbs % B
  let n := decide (o.args.1 < 0)
  let m := decide (o.args.2 < 0)
  let x := qNumerator (mag a b) n
  let y := qNumerator (mag c d) m
  ∀ p,
    let args := qArgs p a b c d n m false false
    match o with
    | .plus .. => Refines signedAddBody (args ++ qOutput p (x+y) false)
    | .times .. => Refines signedMulBody (args ++ qOutput p ((x*y).tdiv B) false)
    | .divide .. => Refines signedDivBody (args ++
        (if mag c d = 0 then qStores p (B-1) (B-1) (n ^^ m).toNat 1
         else qOutput p ((x*B).tdiv y) false))
    | .root .. => Refines scaledRootBody
        (params [p,a,b] ++ pairOut p (Nat.sqrt (mag a b * B)))

theorem sampleg_op {o : GOp} (ho : o.OK) : o.Probe := by
  obtain ⟨hx,hy,_,h⟩ := ho
  have ha : o.args.1.natAbs/B < B := by unfold B at *; omega
  have hb : o.args.1.natAbs%B < B := Nat.mod_lt _ (by decide)
  have hc : o.args.2.natAbs/B < B := by unfold B at *; omega
  have hd : o.args.2.natAbs%B < B := Nat.mod_lt _ (by decide)
  intro p
  cases o with
  | plus x y => exact signed_add p _ _ _ _ (decide (x < 0)) (decide (y < 0)) false false ha hb hc hd
  | times x y => exact signed_mul p _ _ _ _ (decide (x < 0)) (decide (y < 0)) false false ha hb hc hd
  | divide x y => exact signed_div p _ _ _ _ (decide (x < 0)) (decide (y < 0)) false false ha hb hc hd
  | root x => exact scaled_root p _ _ ha hb

structure GTable where
  count : Nat
  cumulative : Nat → Nat
  base : Int
  step : Nat
  mass : Nat → Nat → Nat

structure GTape where
  word : Nat → Nat
  size : Nat
  fit : ∀ i < size, word i < B
  padded : Bool

def GTable.width (t : GTable) := if t.step > 1 then 3 else 1

def GTable.trial (t : GTable) (w : GTape) (pos : Nat) : Bool × Int :=
  let k := (search 0 (rankOf t.cumulative t.count (w.word pos)) t.cumulative (0,t.count)).2
  let within := if t.step > 1 then w.word (pos+1) &&& (t.step-1) else 0
  let off := k/2 * t.step + within
  let prev := if k = 0 then 0 else t.cumulative (k-1)%B
  let envelope := (t.cumulative k % B + B - prev)%B
  (decide (t.step ≤ 1 ∨ envelope * w.word (pos+2) / B < t.mass (k%2) off),
   t.base + (if k%2 = 1 then 1 + (off : Int) else -(off : Int)))

/-- The first accepted trial among at most 128, with the production padded
    reservation or the actual non-padded consumption. -/
structure GDraw (t : GTable) (w : GTape) (start stop tries : Nat) (a : Int) : Prop where
  count : 0 < t.count ∧ t.count ≤ 192
  fit : ∀ j < t.count, t.cumulative j < B*B
  mono : ∀ j k, j ≤ k → k < t.count → t.cumulative j ≤ t.cumulative k
  pos : 0 < t.cumulative (t.count-1)
  stride : 0 < t.step ∧ t.step < 2^54
  trials : tries < 128
  room : stop ≤ w.size
  cursor : stop = start + (if w.padded then 384 else (tries+1)*t.width)
  rejects : ∀ j < tries, (t.trial w (start+j*t.width)).1 = false
  accepted : t.trial w (start+tries*t.width) = (true,a)
  fits : -(2^63) ≤ a ∧ a < 2^63

def GReads (t : GTable) (w : GTape) (start stop tries : Nat) : Prop :=
  (w.padded = true → stop = start + 384) ∧ start < stop ∧ stop ≤ start + 384 ∧
  ∀ j ≤ tries, let i := start + j*t.width
              i + t.width ≤ stop ∧ ∀ p,
                let r := rankOf t.cumulative t.count (w.word i)
                let s := search 0 r t.cumulative (0,t.count)
                FirstBin t.cumulative t.count r s.2 ∧
                Refines lookupBody (tableReads p 0 (w.word i) t.count t.cumulative ++
                  (s.1 ++ [.write32 (address p 0) s.2]))

theorem sampleg_draw {t w start stop tries a} (h : GDraw t w start stop tries a) :
    GReads t w start stop tries := by
  have cursor := h.cursor
  have ht := h.trials
  have bound : start < stop ∧ stop ≤ start+384 ∧
      ∀ j ≤ tries, start + j*t.width + t.width ≤ stop := by
    unfold GTable.width at cursor ⊢
    split_ifs at cursor ⊢ <;> refine ⟨by omega, by omega, fun j hj => by omega⟩
  refine ⟨fun hp => by simpa [hp] using cursor, bound.1, bound.2.1, ?_⟩
  intro j hj
  have r := bound.2.2 j hj
  have pos : 0 < t.width := by unfold GTable.width; split <;> decide
  exact ⟨r, fun p => lookup p 0 _ _ _ h.count.1 h.count.2
    (w.fit _ (by have := h.room; omega)) h.fit h.mono h.pos⟩

/-- Power and squared norm, expressed as raw Q64.64 numerators. -/
def gPow (radix i : Nat) : Int := (radix^i : Nat) * (B : Int)
def gNorm (radix : Nat) : Nat → Int
  | 0 => B
  | i+1 => gNorm radix i + (GOp.times (gPow radix (i+1)) (gPow radix (i+1))).eval

def gInit (radix : Nat) : Nat → List GOp
  | 0 => []
  | i+1 =>
    let w := gPow radix (i+1)
    gInit radix i ++ [.times (gPow radix i) ((radix : Int)*B), .times w w,
      .plus (gNorm radix i) (GOp.times w w).eval]

structure GRequest where
  ops : List GOp
  center : Int
  sigma : Int

def gRequest (h denom width prev norm : Int) (digit : Bool) : GRequest :=
  let num := GOp.times width (GOp.root prev).eval
  let den := if digit then (GOp.root norm).eval else denom
  let c := GOp.divide h denom
  let s := GOp.divide num.eval den
  ⟨[.root prev,num] ++ (if digit then [.root norm] else []) ++ [c,s], c.eval,s.eval⟩

/-- A row of the digit loop. The lift call occupies index D. The remaining
    requests are made at D-1 down to 1, leaving index zero for the residual. -/
structure GRow where
  radix : Nat
  p : Nat
  v : Nat
  width : Int
  digit : Nat → Int
  cursor : Nat → Nat
  tries : Nat → Nat
  init : Int → Int → GTable

def GRow.req (r : GRow) (i : Nat) (h : Int) : GRequest :=
  let prod := GOp.times (h*B) (gPow r.radix i)
  let n := gNorm r.radix i
  let q := gRequest prod.eval n r.width (gNorm r.radix (i-1)) n true
  {q with ops := prod :: q.ops}

def GRow.liftReq (r : GRow) (k : Nat) : GRequest :=
  let q := gRequest (-((r.v : Int)*B)) ((r.p : Int)*B) r.width (gNorm r.radix k) 0 false
  let product := GOp.times (r.digit (k+1)*B) ((r.p : Int)*B)
  {q with ops := gInit r.radix k ++ q.ops ++ [product, .plus ((r.v : Int)*B) product.eval]}

def GRow.table (r : GRow) (q : GRequest) := r.init q.center q.sigma

def GCall (w : GTape) (r : GRow) (i : Nat) (q : GRequest) :=
  (∀ o ∈ q.ops, GOp.OK o) ∧
  GDraw (r.table q) w (r.cursor i) (r.cursor (i-1)) (r.tries i) (r.digit i)

def GCallProof (w : GTape) (r : GRow) (i : Nat) (q : GRequest) :=
  (∀ o ∈ q.ops, GOp.Probe o) ∧
  GReads (r.table q) w (r.cursor i) (r.cursor (i-1)) (r.tries i)

private theorem callProof {w r i q} (h : GCall w r i q) : GCallProof w r i q :=
  ⟨fun o ho => sampleg_op (h.1 o ho), sampleg_draw h.2⟩

def gNext (r : GRow) (i : Nat) (h : Int) := h - r.digit i * (r.radix^i : Nat)

def GDigits (w : GTape) (r : GRow) : Nat → Int → Prop
  | 0, h => h.natAbs < 2^63 ∧ r.digit 0 = h
  | i+1, h =>
    GCall w r (i+1) (r.req (i+1) h) ∧ -(2^63) ≤ h ∧ h < 2^63 ∧
    r.radix^(i+1) < B ∧ (r.digit (i+1)).natAbs * r.radix^(i+1) < B ∧
    (gNext r (i+1) h).natAbs < B ∧ GDigits w r i (gNext r (i+1) h)

def GDigitProof (w : GTape) (r : GRow) : Nat → Int → Prop
  | 0, h => h.natAbs < 2^63 ∧ r.digit 0 = h
  | i+1, h =>
    GCallProof w r (i+1) (r.req (i+1) h) ∧
    (∀ p, Refines sampleGUpdateBody
      (params [p,ofInt 64 h,ofInt 64 (r.digit (i+1)),r.radix^(i+1)] ++
       SamplerStep.result p (gNext r (i+1) h))) ∧
    GDigitProof w r i (gNext r (i+1) h)

def gDot (r : GRow) : Nat → Int
  | 0 => r.digit 0
  | i+1 => gDot r i + r.digit (i+1)*(r.radix^(i+1) : Nat)

private theorem digitsProof {w r k h} (ok : GDigits w r k h) :
    GDigitProof w r k h ∧ gDot r k = h ∧
    (w.padded = true → r.cursor 0 = r.cursor k + 384*k) ∧
    r.cursor k + k ≤ r.cursor 0 ∧ r.cursor 0 ≤ r.cursor k + 384*k := by
  induction k generalizing h with
  | zero =>
    simp only [GDigits] at ok
    exact ⟨ok,ok.2,by simp,by simp,by simp⟩
  | succ i ih =>
    rw [GDigits] at ok
    obtain ⟨call,hl,hh,hw,hm,hz,rest⟩ := ok
    obtain ⟨more,eq,pad,lo,hi⟩ := ih rest
    have cp := callProof call
    have fit := call.2.fits
    have range := cp.2
    rw [Nat.add_sub_cancel] at range
    refine ⟨⟨cp, fun p => sampleg_update _ _ _ _ hl hh fit.1 fit.2 hw hm hz, more⟩,
      ?_, ?_, by have := range.2.1; omega, by have := range.2.2.1; omega⟩
    · rw [gDot,eq,gNext,sub_add_cancel]
    · intro hp
      have := range.1 hp
      have := pad hp
      omega

def GRow.lift (r : GRow) (k : Nat) : Int := r.v + r.digit (k+1) * (r.p : Int)

def GSuccess (w : GTape) (r : GRow) (k : Nat) :=
  2 ≤ r.radix ∧ r.v < r.p ∧ GCall w r (k+1) (r.liftReq k) ∧
    GDigits w r k (r.lift k)

def GResult (w : GTape) (r : GRow) (k : Nat) :=
  GCallProof w r (k+1) (r.liftReq k) ∧ GDigitProof w r k (r.lift k) ∧
  gDot r k = r.lift k ∧ gDot r k ≡ (r.v : Int) [ZMOD (r.p : Int)] ∧
  (w.padded = true → r.cursor 0 = r.cursor (k+1) + 384*(k+1)) ∧
  r.cursor (k+1) + k+1 ≤ r.cursor 0 ∧ r.cursor 0 ≤ r.cursor (k+1) + 384*(k+1)

theorem sampleg_row {w r k} (ok : GSuccess w r k) : GResult w r k := by
  have cp := callProof ok.2.2.1
  have range := cp.2
  rw [Nat.add_sub_cancel] at range
  obtain ⟨steps,eq,pad,lo,hi⟩ := digitsProof ok.2.2.2
  refine ⟨cp,steps,eq,?_,?_,by have := range.2.1; omega,by have := range.2.2.1; omega⟩
  · rw [eq, GRow.lift, Int.ModEq, Int.add_mul_emod_self_right]
  · intro hp
    have := range.1 hp
    have := pad hp
    omega

/-- Flattened samplePre order j = (row * towers + limb) * N + coefficient.
    k+1 is the digit count. Every call starts where the previous one ended. -/
theorem sampleg_towers (w : GTape) (r : Nat → GRow) (cursor : Nat → Nat)
    (rows towers n k : Nat)
    (ok : ∀ j < rows*towers*n, GSuccess w (r j) k)
    (start : ∀ j < rows*towers*n, (r j).cursor (k+1) = cursor j)
    (stop : ∀ j < rows*towers*n, (r j).cursor 0 = cursor (j+1)) :
    (∀ j < rows*towers*n, GResult w (r j) k) ∧
    ∀ i ≤ rows*towers*n, cursor 0 + i*(k+1) ≤ cursor i ∧
      cursor i ≤ cursor 0 + i*(384*(k+1)) ∧
      (w.padded = true → cursor i = cursor 0 + i*(384*(k+1))) := by
  refine ⟨fun j hj => sampleg_row (ok j hj), ?_⟩
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have step := (sampleg_row (ok i hi)).2.2.2.2
    rw [start i hi, stop i hi] at step
    obtain ⟨pad,lo,up⟩ := step
    obtain ⟨lo',up',pad'⟩ := ih (by omega)
    rw [Nat.succ_mul i (k+1), Nat.succ_mul i (384*(k+1)), ← Nat.add_assoc,
      ← Nat.add_assoc (cursor 0) (i*(384*(k+1)))]
    rw [Nat.add_assoc (cursor i) k 1] at lo
    refine ⟨(Nat.add_le_add_right lo' _).trans lo, up.trans (Nat.add_le_add_right up' _), ?_⟩
    intro hp
    rw [pad hp, pad' hp]

#print axioms sampleg_op
#print axioms sampleg_draw
#print axioms sampleg_row
#print axioms sampleg_towers
end ExpLUT
