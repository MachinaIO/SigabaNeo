import Obfuscation.StrongXiO.Lemmas

/-! Test the strong XiO interface on two projections and malformed outputs. -/

namespace AdvancedCryptography.Tests.StrongXiO

open SigabaNeo SigabaNeo.Primitives Cslib.Circuits

-- An unused gate changes the size without changing the projection.
private def projection (i : Fin 2) (b : Bool) : Crypto.BooleanCircuit 2 1 :=
  ⟨.gate .empty ⟨.con b, Fin.elim0⟩, fun _ ↦ .input i⟩

private abbrev circuits : StrongXiO.Params where
  n := 2
  m := 1
  Desc := Fin 4
  circuit := ![projection 0 false, projection 0 true, projection 1 false,
    Circuit.wiring (fullSignature 2 Bool) (fun _ ↦ 0)]
  width := 2
  width_pos := by decide
  decode c := if c = 0#2 then some (projection 0 false)
    else if c = 1#2 then some (projection 1 false) else none

private noncomputable def testPrimitive :=
  StrongXiO (fun _ ↦ circuits) ⟨1 / 2, by constructor <;> norm_num⟩ []

example : testPrimitive.oracles = [] := rfl
example : (testPrimitive.sig .Obf).randomized = true := rfl
example (κ : ℕ) : testPrimitive.encodeParams κ = List.replicate κ true := rfl

example : circuits.Eligible 0 1 := ⟨rfl, fun _ ↦ rfl⟩

-- Same size, different functions.
example : ¬ circuits.Eligible 0 2 :=
  fun h ↦ Bool.false_ne_true (congrFun (h.2 ![false, true]) 0)

-- Same function, different sizes.
example : ¬ circuits.Eligible 0 3 := fun h ↦ Nat.one_ne_zero h.1

example (x) : circuits.CorrectAt 1 x 0#2 := rfl
example : ¬ circuits.CorrectAt 1 ![false, true] 1#2 := by
  intro h
  exact Bool.false_ne_true (congrFun (Option.some.inj h) 0).symm

example (x) : ¬ circuits.CorrectAt 1 x 2#2 := by
  change ¬ (none : Option (Cslib.BitString 1)) = some _
  simp

example (O : Oracle) (h : O.ops ≠ 0) (impl : ℕ → Impl StrongXiO.sig O.ops)
    (I : ℕ → OracleImpl O.ops) : ¬ testPrimitive.prop .Indistinguishability O impl I :=
  fun hs ↦ h (hs 0).choose

end AdvancedCryptography.Tests.StrongXiO
