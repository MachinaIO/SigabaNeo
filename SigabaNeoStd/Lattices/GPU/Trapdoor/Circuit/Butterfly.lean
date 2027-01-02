import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Modular
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Route
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Stages

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Transform Store Runtime.Network SigabaNeo.Lattices.NTT

/-- A public transform descriptor. The coefficient and root arrays both come
from the current frame, including when the key is supplied by the caller. -/
structure RowSpec where
  src : Compiled.Span
  table : Compiled.Span
  p : ℕ
  w : ℕ
  n : ℕ
  inv : Bool

namespace RowSpec

variable (q : RowSpec) {u : Buffers} {C : Context}

def data (b : Bank) : Transform.Row :=
  ⟨b.array q.src.slot q.src.start q.w,b.array q.table.slot q.table.start 8,q.p⟩

def coeff (x : Ram C) := x.array q.src.slot q.src.start q.w
def root (x : Ram C) := x.array q.table.slot q.table.start 8

def twist (x : Ram C) (a : NatWire C) (j : ℕ) :=
  Modular.product q.p a (q.root x j) (q.root x (q.n+j))

def normalize (x : Ram C) (a : NatWire C) :=
  Modular.product q.p a (q.root x (2*q.n)) (q.root x (2*q.n+1))

@[simp] theorem coeff_eq (x : Ram C) (i : ℕ) (r : C.Input) :
    (q.coeff x i).read r = (q.data (x.read r)).src i := Ram.read_array ..

@[simp] theorem root_eq (x : Ram C) (i : ℕ) (r : C.Input) :
    (q.root x i).read r = (q.data (x.read r)).roots i := Ram.read_array ..

@[simp] theorem twist_eq (x : Ram C) (a : NatWire C) (j : ℕ) (r : C.Input) :
    (q.twist x a j).read r = (q.data (x.read r)).twist q.n (a.read r) j := by
  rw [twist,Modular.product_eq,root_eq,root_eq]; rfl

@[simp] theorem normalize_eq (x : Ram C) (a : NatWire C) (r : C.Input) :
    (q.normalize x a).read r = (q.data (x.read r)).normalize q.n (a.read r) := by
  rw [normalize,Modular.product_eq,root_eq,root_eq]; rfl

abbrev Vector (C : Context) := Word C (8*(q.w*q.n))

variable {k n : ℕ}

/-- Materialize one result per butterfly or tile. Only slices of this
bank, never its defining arithmetic, go to the individual output ports. -/
def spread (n : ℕ) (f : ℕ → Word C k) (owner : ℕ → ℕ)
    (pick : {D : Context} → Word D k → ℕ → NatWire D) : q.Vector C :=
  (Word.collectBlocks f n).share (.constant 0 0) fun z _ ↦
    ports q.w q.n fun i ↦ pick (z.slice (k * owner i) k) i

theorem spread_eq (f : ℕ → Word C k) (owner : ℕ → ℕ)
    (pick : {D : Context} → Word D k → ℕ → NatWire D)
    (r : C.Input) (i : ℕ) (hi : i < q.n) (ho : owner i < n) (v : ℕ)
    (h : ∀ {D : Context} (s : D.Input) (z : Word D k),
      z.bits s = (f (owner i)).bits r → (pick z i).read s % 2^(8*q.w) = v) :
    extracts q.w ((q.spread n f owner pick).bits r) i = v := by
  apply shared _ _ _ _ (fun a ↦ extracts q.w a i = v)
  intro D s z _ hz _
  rw [ports_extracts _ _ _ hi]
  apply h
  rw [Word.bits_slice,hz]
  exact Word.blockAt_collect _ _ _ ho

theorem spread_work (n : ℕ) (f : ℕ → Word C k) (owner : ℕ → ℕ)
    (pick : {D : Context} → Word D k → ℕ → NatWire D)
    (pins : ∀ {D : Context} (z : Word D k) (i : ℕ),
      (pick z i).wire.net.schedule.count = z.net.schedule.count) :
    (q.spread n f owner pick).net.schedule.count =
      ∑ i ∈ Finset.range n, (f i).net.schedule.count := by
  simp only [spread,Word.share_work,Word.collectBlocks_work,ports_work,pins,
    Word.slice_work,Word.first_work,Finset.sum_const_zero,Nat.add_zero]
  rfl

def pairBits (k a b : ℕ) := BitVec.ofNat k a ++ BitVec.ofNat k b

def side (k : ℕ) (z : Word C (k+k)) (right : Bool) :=
  ofWord (if right then Word.lower k k z else Word.upper k k z)

theorem side_eq {z : Word C (k+k)} {r : C.Input} {a b : ℕ}
    (hz : z.bits r = pairBits k a b) (right : Bool) :
    (side k z right).read r = (if right then b else a) % 2^k := by
  obtain ⟨l,h⟩ := Word.split_bits (m:=k) (n:=k) hz
  cases right <;> simp only [side,↓reduceIte,Bool.false_eq_true,read_ofWord,h,l,BitVec.toNat_ofNat]

/-- The inverse twiddle is consumed by both the sum and the difference. -/
def combine (u : Buffers) (x : Frame u C) (j : ℕ) (a b : NatWire C) :=
  let z := if q.inv then q.twist (wires u x) b j else b
  x.shareThree a.wire z.wire fun y t v ↦
    let l := ofWord t
    let h := ofWord v
    let sub := Modular.subWord (2^64) q.p l h
    let d := if q.inv then sub else q.twist (wires u y) sub j
    ((Modular.add64 h l q.p).low (8*q.w)).cat (d.low (8*q.w))

theorem combine_eq (x : Frame u C) (j : ℕ) (a b : NatWire C) (r : C.Input) :
    let f := (q.data (view u (x.bits r))).pair q.n q.inv j (a.read r) (b.read r)
    (q.combine u x j a b).bits r = pairBits (8*q.w) (f false) (f true) := by
  apply Word.shareThree_eq
  intro D s y t v hy ht hv
  have hl : (ofWord t).read s = a.read r := congrArg BitVec.toNat ht
  have hh : (ofWord v).read s =
      (if q.inv then q.twist (wires u x) b j else b).read r := congrArg BitVec.toNat hv
  simp only [Word.bits_cat,bits_low,apply_ite (fun w : NatWire D ↦ w.read s),twist_eq,
    Modular.subWord_eq,Modular.add64_eq,hl,hh,apply_ite (fun w : NatWire C ↦ w.read r),
    read_wires,hy]
  rfl

def step (u : Buffers) (x : Frame u C) (a : q.Vector C) (h : ℕ) :=
  q.spread (q.n/2) (fun i ↦ q.combine u x (exponent q.n h i)
    (lane q.w a (position h i false)) (lane q.w a (position h i true)))
    (butterfly h) fun z i ↦ side (8*q.w) z (second h i)

/-- The previous level is shared by the entire next level. -/
def levels (u : Buffers) (x : Frame u C) : ℕ → q.Vector C
  | 0 => ports q.w q.n fun i ↦
    let b := wires u x
    if q.inv then q.coeff b i else q.twist b (q.coeff b i) i
  | j+1 => x.share (levels u x j) fun y a ↦
      q.step u y a (half q.n q.inv (2^j))

theorem levels_eq (pow : q.n = 2^q.n.log2) (x : Frame u C) (r : C.Input)
    (j : ℕ) (hj : j ≤ q.n.log2) (i : ℕ) (hi : i < q.n) :
    extracts q.w ((q.levels u x j).bits r) i =
      (q.data (view u (x.bits r))).stages q.w q.n q.inv j i := by
  induction j generalizing i with
  | zero =>
    rw [levels,ports_extracts _ _ _ hi]
    simp only [apply_ite (fun a : NatWire C ↦ a.read r),twist_eq,coeff_eq,read_wires]
    rfl
  | succ j ih =>
    rw [levels]
    let h := half q.n q.inv (2^j)
    let d := q.data (view u (x.bits r))
    apply shared _ _ _ _ (fun z ↦ extracts q.w z i = d.stages q.w q.n q.inv (j+1) i)
    intro D s y a hy ha
    have paired : Pairing q.n h := Pairing.pow pow q.inv hj
    have prev (side : Bool) : (lane q.w a (position h (butterfly h i) side)).read s =
        d.stages q.w q.n q.inv j (position h (butterfly h i) side) := by
      rw [read_lane,ha]
      exact ih (by omega) _ (paired.inside (paired.owner_lt hi) side)
    unfold step
    apply q.spread_eq _ _ _ _ i hi (paired.owner_lt hi)
    intro E t z hz
    rw [combine_eq,hy,prev,prev] at hz
    rw [side_eq hz,Nat.mod_mod]
    change _ = d.pass q.w q.n q.inv h (d.stages q.w q.n q.inv j) i
    unfold Transform.Row.pass
    dsimp only
    cases second h i <;> rfl

def ordinary (u : Buffers) (x : Frame u C) : q.Vector C :=
  if q.inv then
    x.share (q.levels u x q.n.log2) fun y a ↦
      let b := wires u y
      ports q.w q.n fun i ↦ q.twist b (q.normalize b (lane q.w a i)) i
  else q.levels u x q.n.log2

theorem ordinary_eq (pow : q.n = 2^q.n.log2) (x : Frame u C) (r : C.Input)
    (i : ℕ) (hi : i < q.n) :
    extracts q.w ((q.ordinary u x).bits r) i =
      (q.data (view u (x.bits r))).result q.w q.n q.inv i := by
  rw [ordinary,Transform.Row.result]
  dsimp only
  split
  · let d := q.data (view u (x.bits r))
    apply shared _ _ _ _ (fun z ↦ extracts q.w z i =
      d.finish q.w q.n (d.stages q.w q.n q.inv q.n.log2) i)
    intro D s y a hy ha
    rw [ports_extracts _ _ _ hi,twist_eq,normalize_eq,read_wires,hy,read_lane,ha]
    have e := q.levels_eq pow x r q.n.log2 le_rfl i hi
    unfold extracts at e
    rw [e]
    rfl
  · exact q.levels_eq pow x r _ le_rfl _ hi

end RowSpec

end SigabaNeo.Lattices.GPU.Trapdoor.NAND
