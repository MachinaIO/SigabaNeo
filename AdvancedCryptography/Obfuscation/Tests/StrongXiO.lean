import Obfuscation.StrongXiO.Lemmas

/-! Test the strong XiO interface on two projections. -/

namespace AdvancedCryptography.Tests.StrongXiO

open SigabaNeo SigabaNeo.Primitives Cslib.Circuits

-- An unused gate changes the size without changing the projection.
private def projection (i : Fin 2) (b : Bool) : Crypto.BooleanCircuit 2 1 :=
  ⟨.gate .empty ⟨.con b, Fin.elim0⟩, fun _ ↦ .input i⟩

private abbrev circuits : StrongXiO.Params where
  n := 2
  m := 1
  Desc := Fin 4
  «circuit» := ![projection 0 false, projection 0 true, projection 1 false,
    Circuit.wiring (fullSignature 2 Bool) (fun _ ↦ 0)]
  width := 2
  width_pos := by decide

private noncomputable def testPrimitive :=
  StrongXiO (fun _ ↦ circuits) ⟨1 / 2, by constructor <;> norm_num⟩
    Growth.linearExponent Growth.linearExponent []

example : testPrimitive.oracles = [] := rfl
example : (testPrimitive.sig .Obf).randomized = true := rfl
example : (testPrimitive.sig .Eval).randomized = false := rfl
example : (testPrimitive.sig .Eval).inputs = ["c", "x"] := rfl
example : (testPrimitive.sig .Eval).outputs = ["y"] := rfl
example (κ : ℕ) : testPrimitive.encodeParams κ = List.replicate κ true := rfl

-- A circuit containing only Obf no longer matches the primitive.
example {R : Registry} (u : Submission testPrimitive R)
    (missing : u.circuit.algorithm? "Eval" = none) : ¬ u.Matches := by
  intro h
  have existsEval : (u.circuit.algorithm? "Eval").isSome = true := h.2 .Eval
  rw [missing] at existsEval
  contradiction

-- The circuit semantics reads bit vectors least significant bit first.
example : circuits.run 2 (1#2) = ![false] := by decide
example : circuits.run 0 (1#2) = ![true] := by decide

example : circuits.Equivalent 0 1 := ⟨rfl, fun _ ↦ rfl⟩

-- Same size, different functions.
example : ¬ circuits.Equivalent 0 2 :=
  fun h ↦ Bool.false_ne_true (congrFun (h.2 ![false, true]) 0)

-- Same function, different sizes.
example : ¬ circuits.Equivalent 0 3 := fun h ↦ Nat.one_ne_zero h.1

end AdvancedCryptography.Tests.StrongXiO
