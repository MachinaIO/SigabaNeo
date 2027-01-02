import SigabaNeoStd.Circuit.Unsigned.Fields
import SigabaNeoStd.Circuit.Unsigned.Iterate
import SigabaNeoStd.Lattices.GPU.Runtime.LanesCircuit
import SigabaNeoStd.Lattices.GPU.Runtime.Operator
import SigabaNeoStd.Lattices.GPU.Runtime.Decompose

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Network NatWire

namespace Decompose

variable {C : Context}

local notation "B" => (2^64 : ℕ)

private def signedBits (b : Bool) (m : ℕ) : BitVec 65 :=
  BitVec.ofNat 1 b.toNat ++ BitVec.ofNat 64 m

private def startWire (v : Input) (x : Bus C) (i : ℕ) :=
  let q := v.q i
  ((load x v.s.width (v.src i)).rem q).wire.share (.constant 0 0) fun a _ ↦
    let raw := ofWord a
    let sign := if v.balanced then (lit (q/2)).lt raw else Flag.lit false
    let mag := if v.balanced then mux sign ((lit q).sub raw) raw else raw
    let adj := if v.balanced then mag.sub (bit sign) else mag
    let seed := if v.shift = 0 then mag else (adj.shr v.shift).add ((adj.shr (v.shift-1)).rem 2)
    ((bit sign).low 1).cat (seed.low 64)

private theorem startWire_eq (v : Input) (x : Bus C) (r : C.Input) (i : ℕ) :
    (startWire v x i).bits r =
      let u := {v with x := values x r}
      signedBits (u.negative i) (u.seed i) := by
  apply Word.share_eq
  intro D s a _ ha _
  have e : (ofWord a).read s = (Input.raw {v with x := values x r} i) := by
    rw [read_ofWord,ha]
    exact (read_rem ..).trans (congrArg (· % v.q i) (read_load ..))
  simp only [Word.bits_cat,bits_low,read_bit,apply_ite (fun f : Flag D ↦ f.test s),
    Flag.test_lit,test_lt,read_lit,apply_ite (fun z : NatWire D ↦ z.read s),read_mux,read_sub,
    read_shr,read_add,read_rem,e]
  simp only [signedBits,Input.seed,Input.rounded,Input.adjusted,Input.magnitude,Input.negative]
  cases v.balanced <;> simp
  rfl

private def carry (balanced : Bool) (b : ℕ) (qr : Word C (64+64)) :=
  let q := Word.upper 64 64 qr
  let a := (ofWord (Word.lower 64 64 qr)).shl 1
  if balanced then ((lit b).lt a).or ((q.pin 0).and (a.eq (lit b))) else Flag.lit false

private theorem carry_eq {v : Input} (h : Valid v) {i d : ℕ}
    {qr : Word C (64+64)} {r : C.Input}
    (e : qr.bits r = PublicDivision.pairBits 64 (v.remaining i d/v.radix) (v.rem i d)) :
    (carry v.balanced v.radix qr).test r = v.flip i d := by
  obtain ⟨hq,ha⟩ := Word.split_bits e
  have hh := (Nat.div_le_self (v.remaining i d) v.radix).trans_lt (h.bounds i d).1
  have rem := Word.scalar ha (h.rem i d)
  have lt : v.remaining i d%v.radix < v.radix := Nat.mod_lt _ (by have := h.radix; omega)
  rw [carry,Input.flip,Input.up]
  split
  · rename_i ok
    apply Bool.eq_iff_iff.mpr
    simp only [Flag.test_or,Flag.test_and,test_lt,read_lit,NatWire.test_eq,read_shl,rem,
      Word.test_pin,hq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hh,pow_zero,Nat.div_one,pow_one,
      Input.rem,ok,Bool.true_and,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq]
    omega
  · rename_i no
    simp [Bool.eq_false_iff.mpr no]

private def digitStep (v : Input) (z : U64 C) (sign : Word C 1) : Word C (64+65) :=
  if !v.balanced then
    (divRem v.radix z).share sign fun qr b ↦
      (Word.upper 64 64 qr).cat (b.cat (Word.lower 64 64 qr))
  else if B ≤ v.radix then (Word.constant 64 0).cat (sign.cat z) else
  (divRem v.radix z).share sign fun qr b ↦
    ((bit (carry v.balanced v.radix qr)).low 1).share (b.cat qr) fun f y ↦
      let up := f.asFlag
      let a := Word.lower 1 (64+64) y
      let neg := ((Word.upper 1 (64+64) y).eq f).inv
      let q := ofWord (Word.upper 64 64 a)
      let m := ofWord (Word.lower 64 64 a)
      let mag := mux up ((lit v.radix).sub m) m
      ((q.add (bit up)).low 64).cat (((bit neg).low 1).cat (mag.low 64))

private theorem digitStep_eq {v : Input} (h : Valid v) {i d : ℕ}
    {z : U64 C} {sign : Word C 1} {r : C.Input}
    (hz : z.bits r = BitVec.ofNat 64 (v.remaining i d))
    (hs : sign.bits r = BitVec.ofNat 1 (v.negative i).toNat) :
    (digitStep v z sign).bits r =
      BitVec.ofNat 64 (v.remaining i (d+1)) ++ signedBits (v.minus i d) (v.mag i d) := by
  rw [digitStep]
  split
  · rename_i unbalanced
    have no : v.balanced = false := by simpa using unbalanced
    apply Word.share_eq
    intro D s qr b he hb
    rw [divRem_eq,hz,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (h.bounds i d).1] at he
    obtain ⟨top,bot⟩ := Word.split_bits he
    rw [Word.bits_cat,Word.bits_cat,top,bot,hb,hs]
    simp [signedBits,Input.remaining,Input.minus,Input.mag,Input.rem,Input.flip,Input.up,no]
  split
  · rename_i large
    have lt := (h.bounds i d).1.trans_le large
    have no : v.flip i d = false := Bool.eq_false_iff.mpr fun e ↦
      (h.flip e).1.not_ge large
    simp only [Word.bits_cat,Word.bits_constant,hz,hs,Input.remaining,Input.minus,Input.mag,
      no,Bool.false_eq_true,ite_false,Input.rem,Nat.mod_eq_of_lt lt,Nat.div_eq_of_lt lt,
      show v.up (v.remaining i d) = false from no,Bool.toNat_false,Nat.zero_add,
      Bool.xor_false,signedBits]
  · apply Word.share_eq
    intro D s qr b he hb
    rw [divRem_eq,hz,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (h.bounds i d).1] at he
    have flip := carry_eq (i:=i) (d:=d) h he
    apply Word.share_eq
    intro E u f y hf hy
    rw [bits_low,read_bit,flip] at hf
    rw [Word.bits_cat,hb,hs,he] at hy
    obtain ⟨sb,pair⟩ := Word.split_bits hy
    obtain ⟨top,bot⟩ := Word.split_bits pair
    have eq : ∀ a b : Bool, (!decide (BitVec.ofNat 1 a.toNat = BitVec.ofNat 1 b.toNat)) =
        (a ^^ b) := by decide
    have hq := Word.scalar top ((Nat.div_le_self ..).trans_lt (h.bounds i d).1)
    have hm := Word.scalar bot (h.rem i d)
    simp only [Word.bits_cat,bits_low,read_add,hq,read_bit,Word.asFlag_eq hf,Flag.test_inv,
      Word.test_eq,sb,hf,eq,read_mux,read_sub,read_lit,hm]
    rfl

/-- One shift of the output pins puts the new digit at the high end.
After all rounds the least significant digit is at position zero. -/
private def stepWire (v : Input) (state : Word C (64+65*v.digits)) (sign : Word C 1) :=
  (digitStep v (Word.upper 64 (65*v.digits) state) sign).share
    (Word.lower 64 (65*v.digits) state) fun next prev ↦
      (Word.upper 64 65 next).cat (((Word.lower 64 65 next).cat prev).slice 65 (65*v.digits))

private def history (v : Input) (i : ℕ) : ℕ → BitVec (65*v.digits)
  | 0 => 0
  | d+1 => ((signedBits (v.minus i d) (v.mag i d)) ++ history v i d).extractLsb' 65 (65*v.digits)

private theorem history_at (v : Input) (i n j : ℕ) (hn : n ≤ v.digits) (hj : j < n) :
    blockAt 65 (history v i n) (v.digits-n+j) = signedBits (v.minus i j) (v.mag i j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    apply BitVec.eq_of_getLsbD_eq
    intro l hl
    rw [blockAt,BitVec.getLsbD_extractLsb',decide_eq_true hl,Bool.true_and,history,
      BitVec.getLsbD_extractLsb',decide_eq_true (by omega),Bool.true_and,BitVec.getLsbD_append]
    by_cases h : j = n
    · subst j
      rw [ite_eq_right (by omega : ¬ 65 + (65*(v.digits-(n+1)+n)+l) < 65*v.digits),
        show 65 + (65*(v.digits-(n+1)+n)+l)-65*v.digits = l by omega]
    · rw [ite_eq_left (by omega : 65 + (65*(v.digits-(n+1)+j)+l) < 65*v.digits),
        show 65 + (65*(v.digits-(n+1)+j)+l) = 65*(v.digits-n+j)+l by omega,
        ← ih (by omega) (by omega),blockAt,BitVec.getLsbD_extractLsb',decide_eq_true hl,
        Bool.true_and]

def rounds (v : Input) (a : U64 C) (sign : Word C 1) (k : ℕ) :=
  (a.cat (.constant (65*v.digits) 0)).iterate sign k (stepWire v)

/-- The entire sequence is one copy of the transition per digit. Each
destination later reads the same signed digits through static pins. -/
theorem rounds_work (v : Input) (a : U64 C) (sign : Word C 1) (k : ℕ)
    (ha : a.net.schedule.count = 0) (hs : sign.net.schedule.count = 0) :
    (rounds v a sign k).net.schedule.count =
      k * (rounds v a sign 1).net.schedule.count := by
  simp only [rounds,Word.iterate_work,Word.cat_work,Word.constant_work,ha,hs,
    Nat.zero_add,Nat.one_mul]

private theorem rounds_eq {v : Input} (h : Valid v) {i : ℕ}
    {a : U64 C} {sign : Word C 1} {r : C.Input}
    (ha : a.bits r = BitVec.ofNat 64 (v.seed i))
    (hs : sign.bits r = BitVec.ofNat 1 (v.negative i).toNat) (k : ℕ) :
    (rounds v a sign k).bits r =
      BitVec.ofNat 64 (v.remaining i k) ++ history v i k := by
  induction k with
  | zero =>
    change (a.cat (.constant (65*v.digits) 0)).bits r = _
    rw [Word.bits_cat,ha,Word.bits_constant,Input.remaining,history]; rfl
  | succ k ih =>
    rw [rounds,Word.iterate_last]
    apply Word.share_eq
    intro D s x b hx hb
    rw [← rounds,ih] at hx
    rw [stepWire]
    apply Word.share_eq
    intro E t next prev he hp
    obtain ⟨up,lo⟩ := Word.split_bits hx
    rw [digitStep_eq (i:=i) (d:=k) h up (hb.trans hs)] at he
    obtain ⟨hq,hd⟩ := Word.split_bits he
    rw [Word.bits_cat,hq,Word.bits_slice,Word.bits_cat,hd,hp,lo,history]

private def columnWire (v : Input) (x : Bus C) (i : ℕ) :=
  (startWire v x i).share (.constant 0 0) fun y _ ↦
    Word.lower 64 (65*v.digits)
      (rounds v (Word.lower 1 64 y) (Word.upper 1 64 y) v.digits)

private theorem columnWire_eq (v : Input) (x : Bus C) (r : C.Input)
    (h : Valid v) (i : ℕ) :
    (columnWire v x i).bits r = history {v with x := values x r} i v.digits := by
  let u := {v with x := values x r}
  have hu : Valid u := ⟨h.shape,h.radix,h.digits,h.retained,h.keep,h.limbs,
    h.width,h.target,h.small,h.compact,h.limit,h.bound⟩
  apply Word.share_eq
  intro D s y _ hy _
  rw [startWire_eq] at hy
  change y.bits s = BitVec.ofNat 1 (u.negative i).toNat ++ BitVec.ofNat 64 (u.seed i) at hy
  obtain ⟨hs,ha⟩ := Word.split_bits hy
  exact (Word.split_bits (rounds_eq (i:=i) hu ha hs u.digits)).2

/-- Reduce just the selected magnitude for the destination modulus. -/
private def outputDigit (balanced : Bool) (p : ℕ) (digit : Word C 65) :=
  let a := (ofWord (Word.lower 1 64 digit)).rem p
  if !balanced then a else
  a.share (ofWord (Word.upper 1 64 digit)) fun z sign ↦
    let neg := (sign.eq (lit 1)).and (z.eq (lit 0)).inv
    mux neg ((lit p).sub z) z

private theorem outputDigit_eq {v : Input} (h : Valid v) {i d k : ℕ} (hk : k < v.limbs)
    {digit : Word C 65} {r : C.Input} (he : digit.bits r = signedBits (v.minus i d) (v.mag i d)) :
    (outputDigit v.balanced (v.p k) digit).read r = v.result i d k := by
  rw [signedBits] at he
  obtain ⟨hs,hm⟩ := Word.split_bits (m:=1) (n:=64) he
  have m := Word.scalar hm (h.mag i d)
  have f := Word.scalar hs (show (v.minus i d).toNat < 2^1 by cases v.minus i d <;> decide)
  rw [outputDigit]
  split
  · rename_i no
    have e : v.balanced = false := by simpa using no
    rw [read_rem,m]
    simp [Input.result,Input.minus,Input.negative,Input.flip,Input.up,e]
  apply read_share
  intro D s z sign hz hb
  rw [read_rem,m] at hz
  rw [f] at hb
  have lt := Nat.mod_lt (v.mag i d) (h.p hk).1
  simp only [read_mux,Flag.test_and,NatWire.test_eq,Flag.test_inv,read_lit,hz,hb,read_sub,
    Input.result,Bool.and_eq_true,decide_eq_true_eq]
  cases v.minus i d <;> simp
  by_cases e : v.mag i d % v.p k = 0
  · simp [e]
  · rw [ite_eq_right e,Nat.mod_eq_of_lt (show v.p k - v.mag i d % v.p k < v.p k by omega)]

def operator (v : Input) : Operator 1 where
  name := ⟨"GadgetDecompose",by decide⟩
  image := gadgetDecomposeArt
  apply x _ :=
    let u := {v with x := x}
    ⟨u.call,u.value,0⟩
  gates x _ := (Word.collectBlocks (columnWire v x) v.work).share (.constant 0 0) fun bank _ ↦
    reply v.width v.count fun j ↦
      outputDigit v.balanced (v.p (v.limb j)) (cell 65 v.digits bank (v.owner j) (v.digit j))

theorem computes (v : Input) (h : Valid v) : (operator v).Computes := by
  intro C x y r
  let u := {v with x := values x r}
  have hu : Valid u := ⟨h.shape,h.radix,h.digits,h.retained,h.keep,h.limbs,
    h.width,h.target,h.small,h.compact,h.limit,h.bound⟩
  apply Word.share_eq
  intro D s bank _ hb _
  apply Network.output_eq
  intro j hj
  apply outputDigit_eq (v:=u) (i:=v.owner j) (d:=v.digit j) hu (h.limb j)
  rw [cell_eq (columnWire v x) r hb (h.owner _ hj) (h.digit j),columnWire_eq v x r h]
  simpa only [Nat.sub_self,Nat.zero_add] using
    history_at u (v.owner j) u.digits (v.digit j) (le_refl _) (h.digit j)

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl (computes v h)
  · intro x y
    simp only [Operator.sizes,Prod.mk.injEq]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    funext i
    fin_cases i; rfl
  · intro x y hf
    exact correct {v with x := x}
      ⟨h.shape,h.radix,h.digits,h.retained,h.keep,h.limbs,
        h.width,h.target,h.small,h.compact,h.limit,h.bound⟩ hf

end Decompose

end SigabaNeo.Lattices.GPU.Runtime
