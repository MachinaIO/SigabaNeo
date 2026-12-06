import PE.Impl.RingBTVW.Prog.WfRCert
import PE.Impl.RingBTVW.Params.FamilyDegrees
import SigabaNeoStd.Machines.Prog.WeightedPolynomial

/-! Per-gate bounds of the two compiled value-machine steps, on their initialized tape layouts. -/

namespace AdvancedEncryption.RingBTVW.Family.Register
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Sym SigabaNeo.Tape.Prog.StepT
open SigabaNeo.Tape.Prog SigabaNeo.Tape.ValVM
open AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.RingBTVW.Prog.WB2
set_option maxHeartbeats 60000000
set_option maxRecDepth 200000

private abbrev env (n : ℕ) := [0, degree n, modulusBits n, digits n, columns n]
private theorem envDegrees : Degrees env [0,4,2,2,6] :=
   .cons (PolyCost.const _) <| .cons ringUpper <| .cons widthUpper <| .cons digitsUpper <|
   .cons columnsUpper .nil

/-- The joint gate value has degree fourteen, including the term with all four
matrix dimensions. The same bound holds for every auxiliary tape of a step. -/
theorem stepTape_degree (i : Fin 132) :
    PolyCost (fun n => bsT (degree n) (modulusBits n) (digits n) (columns n) i) 14 ∧
    PolyCost (fun n => bsG (degree n) (modulusBits n) (digits n) (columns n) i) 14 := by
  have cert : ∀ j : Fin 132,
      pDegree [0,4,2,2,6] (aGet σSt2 j.val) ≤ 14 ∧
      pDegree [0,4,2,2,6] (aGet σStG2 j.val) ≤ 14 := by decide +kernel
  exact ⟨(envDegrees.polyCost _).weaken (cert i).1, (envDegrees.polyCost _).weaken (cert i).2⟩

def stepTopCost (n : ℕ) := pEval (env n) cStep2
def stepGswCost (n : ℕ) := pEval (env n) cStepG2

theorem stepTop_degree : PolyCost stepTopCost 36 := by
  have h := envDegrees.polyCost cStep2
  rw [show pDegree [0,4,2,2,6] cStep2 = 36 by decide +kernel] at h
  exact h

theorem stepGsw_degree : PolyCost stepGswCost 36 := by
  have h := envDegrees.polyCost cStepG2
  rw [show pDegree [0,4,2,2,6] cStepG2 = 36 by decide +kernel] at h
  exact h

theorem stepTop_bound (n : ℕ) {l : Fin 132 → ℕ}
    (h : l ≤ bsT (degree n) (modulusBits n) (digits n) (columns n)) :
    (simStepP ginvTopP).timeBoundT l ≤ stepTopCost n :=
  (xsound_simStepP (env n) trivial l h).2

theorem stepGsw_bound (n : ℕ) {l : Fin 132 → ℕ}
    (h : l ≤ bsG (degree n) (modulusBits n) (digits n) (columns n)) :
    (simStepP ginvGswP).timeBoundT l ≤ stepGswCost n :=
  (xsound_simStepG (env n) trivial l h).2

end AdvancedEncryption.RingBTVW.Family.Register
