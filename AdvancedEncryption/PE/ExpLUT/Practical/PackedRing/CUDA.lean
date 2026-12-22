import PE.ExpLUT.Practical.PackedRing.Pass
import PE.ExpLUT.Practical.PackedRing.Slots

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
def cudaForward (m : ℕ) (x : Row) : Row := fun i =>
  let o := owner false i
  sharedCT m false o.1 8 (shared false o.1 (first m x)) o.2

def invFirst (m : ℕ) (x : Row) : Row := fun i =>
  let o := owner false i
  sharedGS m false o.1 8 (shared false o.1 x) o.2

def cudaInverse (m : ℕ) (x : Row) : Row := fun i =>
  let o := owner true i
  let z := sharedGS m true o.1 7 (shared true o.1 (invFirst m x)) o.2
  mul32 m z (inverse m N)

theorem first_eq (x : Row) (hi : i < N) : first m x i = upperCT m 7 x i := by
  obtain ⟨hb,hk,he⟩ := addr_owner true hi
  have ha : Cache true (owner true i).1 (shared true (owner true i).1 x) x := fun _ _ => rfl
  have hu := upper_ct (m := m) hb (l := 7) le_rfl ha _ hk
  rw [he] at hu;exact hu

theorem cuda_forward (x : Row) (hi : i < N) : cudaForward m x i = forward m x i := by
  obtain ⟨hb,hk,he⟩ := addr_owner false hi
  have ha : Cache false (owner false i).1 (shared false (owner false i).1 (first m x))
      (upperCT m 7 x) := fun _ hj => first_eq x (owner_addr false hb hj).1
  have hu := low_ct (m := m) hb (l := 8) le_rfl ha _ hk
  rw [he,upper_run] at hu
  refine hu.trans ?_
  have e := run_ct (m := m) (k := 15) (g := 0) (d := 0) (x := x) (y := x) rfl
    (by intros;simp) hi
  rw [mul_zero,zero_add] at e
  exact e

theorem inv_first (x : Row) (hi : i < N) : invFirst m x i = runGS m 8 x i := by
  obtain ⟨hb,hk,he⟩ := addr_owner false hi
  have ha : Cache false (owner false i).1 (shared false (owner false i).1 x)
      (runGS m (globalLog false 0) x) := fun _ _ => rfl
  have hu := cache_gs hb (l := 8) le_rfl ha _ hk
  rw [he] at hu;exact hu

theorem cuda_inverse (x : Row) (hi : i < N) : cudaInverse m x i = backward m x i := by
  obtain ⟨hb,hk,he⟩ := addr_owner true hi
  have ha : Cache true (owner true i).1 (shared true (owner true i).1 (invFirst m x))
      (runGS m (globalLog true 0) x) := fun _ hj => inv_first x (owner_addr true hb hj).1
  have hu := cache_gs hb (l := 7) le_rfl ha _ hk
  rw [he] at hu
  have e := run_gs (m := m) (k := 15) (g := 0) (d := 0) (x := x) (y := x) rfl
    (by intros;simp) hi
  rw [mul_zero,zero_add] at e
  exact congrArg (fun a => mul32 m a (inverse m N)) (hu.trans e)

variable {x : Row} {A : PolyM m}
theorem Coeff.cuda (hx : Coeff m x A) (h : Valid m) : Slots m (cudaForward m x) A := by
  intro i;rw [cuda_forward x i.isLt];exact hx.forward h i

theorem Slots.cuda (hx : Slots m x A) (h : Valid m) : Coeff m (cudaInverse m x) A := by
  intro i;rw [cuda_inverse x i.isLt];exact hx.backward h i

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
