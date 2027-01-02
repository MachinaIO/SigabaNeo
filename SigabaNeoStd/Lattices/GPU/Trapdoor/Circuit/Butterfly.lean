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

def combine (x : Ram C) (j : ℕ) (a b : NatWire C) (side : Bool) :=
  let z := if q.inv then q.twist x b j else b
  let t := Modular.subWord (2^64) q.p a z
  if side then (if q.inv then t else q.twist x t j) else Modular.add64 z a q.p

theorem combine_eq (x : Ram C) (j : ℕ) (a b : NatWire C) (side : Bool) (r : C.Input) :
    (q.combine x j a b side).read r =
      (q.data (x.read r)).pair q.n q.inv j (a.read r) (b.read r) side := by
  simp only [combine,apply_ite (fun v : NatWire C ↦ v.read r),twist_eq,Modular.subWord_eq,
    Modular.add64_eq]
  rfl

abbrev Vector (C : Context) := Word C (8*(q.w*q.n))

def step (x : Ram C) (a : q.Vector C) (h i : ℕ) :=
  let k := butterfly h i
  q.combine x (exponent q.n h k)
    (lane q.w a (position h k false)) (lane q.w a (position h k true)) (second h i)

/-- The previous level is shared by the entire next level. -/
def levels (u : Buffers) (x : Frame u C) : ℕ → q.Vector C
  | 0 => ports q.w q.n fun i ↦
    let b := wires u x
    if q.inv then q.coeff b i else q.twist b (q.coeff b i) i
  | j+1 => x.share (levels u x j) fun y a ↦
      ports q.w q.n (q.step (wires u y) a (half q.n q.inv (2^j)))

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
    rw [ports_extracts _ _ _ hi,step,combine_eq,read_wires,hy,prev,prev]
    rfl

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
