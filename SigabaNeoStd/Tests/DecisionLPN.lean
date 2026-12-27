import SigabaNeoStd.Lattices.LPN

/-! Test the LPN parameter, encoding and registration interfaces. -/

namespace SigabaNeo.Tests

open Cslib SigabaNeo.Lattices

private noncomputable def params := LPN.inversePower 3 ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def family : Assumption :=
  LPN.decision (fun _ : Unit ↦ params) (fun _ ↦ growth(2 ^ (κ ^ (1/3))))

example (D : ℕ) : family.problem () D = .decision (LPN.realLaw (params D))
    (BitString.uniformList ((params D).m * ((params D).n + 1))) := by
  rw [← LPN.idealLaw_eq]
  rfl

example : family.H () =
    LPN.subexponential ⟨1 / 3, by constructor <;> norm_num⟩ := by ext <;> rfl

example : (params 0).n = 1 ∧ (params 0).m = 1 := by decide

example (p : LPN.Params) : (LPN p).problem = .decision (LPN.realLaw p) (LPN.idealLaw p) := rfl

-- The first row has even parity. Only the last label is flipped.
example :
    let A : Fin 3 → BitString 2 := ![![true, true], ![true, false], ![false, true]]
    LPN.encode A (LPN.labels A ![true, true] ![false, false, true]) =
      [true, true, false, true, false, true, false, true, false] := by decide

end SigabaNeo.Tests
