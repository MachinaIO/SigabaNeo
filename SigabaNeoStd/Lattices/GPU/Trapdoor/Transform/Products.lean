import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Butterflies
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Dot
import SigabaNeoStd.Lattices.Trapdoor.MP12.RowSampler

/-!
# Matrix products on the two sets of transform words

A single active coefficient is handled by four thread rows. The same
arithmetic covers a plain product, adding the lower block, and multiplying
with the reversed coefficient view of the left operand.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Transform

open SigabaNeo.Lattices.RingMatrix (reduce)

open SigabaNeo.Lattices.NTT
open Cslib Matrix SigabaNeo.Lattices.Trapdoor.MP12
open scoped SigabaNeo.Lattices.GPU.Trapdoor.Profile
noncomputable section

namespace Table
variable {p m : ℕ} [Fact p.Prime] (t : Table p)

/-- The ring homomorphism computed at a physical slot of the NTT tile. -/
def atSlot (j : Fin 1024) : Negacyclic (ZMod p) 1024 →+* ZMod p where
  toFun x := t.transform x j
  map_zero' := by
    rw [t.transform_eq]
    simpa only [Nat.cast_zero] using
      forward_nat (k := 10) (ne_of_gt t.valid) (t.base : ZMod p) t.root 0 j
  map_one' := by
    rw [t.transform_eq]
    simpa only [Nat.cast_one] using
      forward_nat (k := 10) (ne_of_gt t.valid) (t.base : ZMod p) t.root 1 j
  map_add' x y := by
    simp only [t.transform_eq]
    exact forward_add (k := 10) (ne_of_gt t.valid) (t.base : ZMod p) t.root x y j
  map_mul' x y := by
    simp only [t.transform_eq]
    exact forward_mul (k := 10) (ne_of_gt t.valid) (t.base : ZMod p) t.root x y j

theorem transform_at (x : Negacyclic (ZMod p) 1024) (j : Fin 1024) :
    t.transform x j = t.atSlot j x := rfl

theorem reversed (x : Negacyclic (ZMod p) 1024) (j : Fin 1024) :
    t.transform x j.rev = t.atSlot j (conjugate x) := by
  rw [← transform_at, t.transform_eq, t.transform_eq]
  exact (forward_conjugate (k := 10) (ne_of_gt t.valid) (t.base : ZMod p) t.root x j).symm

def inner (x y : Fin m → ZMod p) (a : ZMod p) : ZMod p :=
  Dot.run p (fun i ↦ (x i).val) (fun i ↦ (y i).val) a.val

include t in
theorem inner_val (hm : m ≤ 196) (x y : Fin m → ZMod p) (a : ZMod p) :
    (inner x y a).val = Dot.run p (fun i ↦ (x i).val) (fun i ↦ (y i).val) a.val := by
  rw [inner, ZMod.val_natCast, Nat.mod_eq_of_lt (Dot.run_lt (by have := t.valid; omega)
    t.small hm (fun i ↦ (x i).val_lt) (fun i ↦ (y i).val_lt) a.val_lt)]

include t in
theorem inner_plain (hm : m ≤ 196) (x y : Fin m → ZMod p) :
    (inner x y 0).val = Dot.product p (fun i ↦ (x i).val) (fun i ↦ (y i).val) := by
  rw [t.inner_val hm, ZMod.val_zero, Dot.run_zero (by have := t.valid; omega) t.small hm
    (fun i ↦ (x i).val_lt) (fun i ↦ (y i).val_lt)]

include t in
theorem inner_eq (hm : m ≤ 196) (x y : Fin m → ZMod p) (a : ZMod p) :
    inner x y a = (∑ i, x i * y i) + a := by
  rw [inner, Dot.run_eq (by have := t.valid; omega) t.small hm (fun i ↦ (x i).val_lt)
    (fun i ↦ (y i).val_lt) a.val_lt]
  simp only [ZMod.natCast_zmod_val]

def combine (x y : Fin m → Negacyclic (ZMod p) 1024) (a : Negacyclic (ZMod p) 1024) :=
  t.restore fun j ↦ inner (fun i ↦ t.transform (x i) j) (fun i ↦ t.transform (y i) j)
    (t.transform a j)

theorem combine_eq (hm : m ≤ 196) (x y : Fin m → Negacyclic (ZMod p) 1024)
    (a : Negacyclic (ZMod p) 1024) : t.combine x y a = (∑ i, x i * y i) + a := by
  refine Eq.trans ?_ (t.restore_transform _)
  apply congrArg t.restore
  funext j
  simp only [t.inner_eq hm, t.transform_at, map_add, map_sum, map_mul]

/-- Canonical word read from an inverse-transformed correction tile. -/
def correctLimb (a z : Fin m → Negacyclic ℤ 1024) (k : Fin 1024) : ℕ :=
  ((t.combine (fun i ↦ reduce 1024 p (a i)) (fun i ↦ reduce 1024 p (z i)) 0).coeffs k).val

theorem correctLimb_eq (hm : m ≤ 196) (a z : Fin m → Negacyclic ℤ 1024) (k : Fin 1024) :
    t.correctLimb a z k = (((∑ i, a i * z i).coeffs k) % p).toNat := by
  simp only [correctLimb, t.combine_eq hm, add_zero, ← map_mul, ← map_sum]
  change ((↑((∑ i, a i * z i).coeffs k) : ZMod p)).val = _
  rw [← ZMod.val_intCast, Int.toNat_natCast]

end Table
end
end SigabaNeo.Lattices.GPU.Trapdoor.Transform
