import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReadback

/-! # Addresses and contents of the final convolution inputs -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Stride

set_option maxRecDepth 49000
set_option maxHeartbeats 6300000


namespace Plan
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}

def primeAt (d : ℕ) := Plane.prime (decide (d = 1))

def emitted (p : Plan) (N : Mem) (k j x y : ℕ) :=
  p.valueAt N k j ((y+x)%2^64) ∧
  ∀ d < p.s.corrections, Word.At N 3 (p.right d+4*p.cell k j) 4 (Signed.residue (primeAt d) x)

def residueAddr (p : Plan) (k j : ℕ) (z : Bool) :=
  let m := p.s.stride*p.s.n%2^64
  let b := if z then m*12%2^64 else (m <<< 3)%2^64
  IntOp.disp (((b+p.addr.work p.s)%2^64+4*p.cell k j)%2^64)

theorem storePlane (f : Source p heap tape M) (u : p.Id) (hk : k < p.s.n) (hj : j < p.digits)
    (hx : x < 2^64) (out : p.emitted N k j x y) {b : Bool} (hb : b.toNat < p.s.corrections) :
    Store ((p.prog heap).env u) N .generic 4 (p.residueAddr k j b) (Residue.residue b x)
      (p.residue k j b.toNat) := by
  have hi := (f.valid.tile hk hj).1
  have hr := f.regions.work b.toNat hb
  have lt := hr.lt f.placed (by decide) hi
  have hw := ShapeFields.stride_lt f.valid.shape
  have addr : p.residueAddr k j b = p.addr.work p.s+p.s.right b.toNat+4*p.cell k j := by
    unfold residueAddr
    rw [Nat.mod_eq_of_lt (show p.s.stride*p.s.n < 2^64 by omega)]
    have right : p.s.right b.toNat = 4*(2+b.toNat)*(p.s.stride*p.s.n) := by
      rw [Shape.right,Shape.left,Nat.mul_assoc (4*(2+b.toNat))]
    apply Eq.trans _ (disp_eq lt)
    apply congrArg IntOp.disp
    rw [right] at lt ⊢
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Bool.toNat_false,Bool.toNat_true,
      Nat.shiftLeft_eq] at lt ⊢ <;> omega
  have eq : primeAt b.toNat = Plane.prime b := by cases b <;> rfl
  rw [addr,Residue.correct _ hx,← eq]
  exact Word.At.store (out.2 _ hb) (hr.generic f.placed f.adm ordinary rfl u.1 u.2 (by decide) hi)

theorem freePlane {d : ℕ} (h : p.residue k j d l) :
    ¬access p.common (p.column k) j l := by
  rintro (v|v)
  · exact outside_draw h v
  exact different v h

theorem onePlane (one : p.s.corrections = 1) (l : Loc) :
    p.residue k j 0 l ∨ p.column k j l ∨ blank l ↔ p.writes k j l := by
  unfold writes
  rw [one]
  simp only [blank,or_false,Nat.lt_one_iff,exists_eq_left]
  exact or_comm

theorem twoPlanes (two : p.s.corrections = 2) (l : Loc) :
    p.residue k j 0 l ∨ p.residue k j 1 l ∨ p.column k j l ∨ blank l ↔ p.writes k j l := by
  unfold writes
  rw [two]
  simp only [blank,or_false]
  constructor
  · rintro (v|v|v)
    · exact .inr ⟨0,by decide,v⟩
    · exact .inr ⟨1,by decide,v⟩
    exact .inl v
  rintro (v|⟨d,h,v⟩)
  · exact .inr (.inr v)
  interval_cases d
  · exact .inl v
  exact .inr (.inl v)

end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
