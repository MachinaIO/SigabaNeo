import SigabaNeoStd.Machines.Prog.MappedClock
import PE.RingBTVW.LayerCipherRegisters
import PE.RingBTVW.LayerSetupCost

namespace AdvancedEncryption.RingBTVW.LayerProgram

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym SigabaNeo.Tape.Prog.StepT Family

/-- Parameters of one BGG or GSW step in the growing ciphertext evaluator. -/
def cipherStepEnv (S n : ℕ) : List ℕ :=
  let m := parameterIndex S n
  [0,degree m,modulusBits m,digits m,1]

private theorem env_degree (S : ℕ) : Degrees (cipherStepEnv S) [17,4,2,2,0] :=
  .cons ((PolyCost.const 0).weaken (by decide)) <| .cons (ring_upper S) <| .cons (width_upper S) <|
    .cons (digits_upper S) <| .cons (PolyCost.const 1) .nil

set_option maxRecDepth 120000
attribute [local irreducible] PolyCost

/-- Tape clock for a single top-row gadget step with its operand and temporary words initialized. -/
theorem bgg_step_clock (S : ℕ) (l : ℕ → Fin 132 → ℕ)
    (fits : ∀ n, l n ≤ bnd (cipherStepEnv S n) σSt2) :
    PolyCost (fun n => (simStepP ginvTopP).timeBoundT (l n)) 26 := by
  have deg : pDegree [17,4,2,2,0] cStep2 ≤ 26 := by decide +kernel
  apply (((env_degree S).polyCost cStep2).weaken deg).mono
  exact fun n => (xsound_simStepP (cipherStepEnv S n) trivial (l n) (fits n)).2

/-- Tape clock for a single two-row GSW gadget step in the second ciphertext register bank. -/
theorem gsw_step_clock (S : ℕ) (l : ℕ → Fin 132 → ℕ)
    (fits : ∀ n, l n ≤ bnd (cipherStepEnv S n) σStG2) :
    PolyCost (fun n => (simStepP ginvGswP).timeBoundT (l n)) 26 := by
  have deg : pDegree [17,4,2,2,0] cStepG2 ≤ 26 := by decide +kernel
  apply (((env_degree S).polyCost cStepG2).weaken deg).mono
  exact fun n => (xsound_simStepG (cipherStepEnv S n) trivial (l n) (fits n)).2

/-- Moving a step into a larger register bank charges the extra length of its
external tapes on every scan. Tape 89 carries the fixed gadget template. -/
private theorem physical_clock {k} (e : Fin 132 ↪ Fin k) (p : Tape.Prog 132)
    (keep : p.Preserves 89) (l : ℕ → Fin k → ℕ)
    (localTime : PolyCost (fun n => p.timeBoundT (l n ∘ e)) 26)
    (ambient : PolyCost (fun n => supB (l n)) 17)
    (reference : ∀ n, (n+1)^10 ≤ l n (e 89)) :
    PolyCost (fun n => (p.map e).timeBoundT (l n)) 33 := by
  unfold PolyCost at ambient
  obtain ⟨C,hC⟩ := ambient
  let ratio n := (C+1)*(n+1)^7
  have hr : PolyCost ratio 7 := by unfold PolyCost; exact ⟨C+1,fun _ => le_rfl⟩
  apply (hr.mul localTime).mono
  intro n
  apply timeBoundT_map_le_mul e 89 (ratio n) (by change 0 < (C+1)*(n+1)^7; positivity) p keep
  intro t _
  calc
    l n t ≤ supB (l n) := le_supB _ _
    _ ≤ C*(n+1)^17 := hC n
    _ ≤ ratio n * (n+1)^10 := by dsimp [ratio]; rw [show 17=7+10 by decide,pow_add,Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ C)
    _ ≤ ratio n * l n (e 89) := Nat.mul_le_mul_left _ (reference n)

theorem bgg_physical_clock {k} (S : ℕ) (e : Fin 132 ↪ Fin k) (l : ℕ → Fin k → ℕ)
    (fits : ∀ n, l n ∘ e ≤ bnd (cipherStepEnv S n) σSt2)
    (ambient : PolyCost (fun n => supB (l n)) 17)
    (reference : ∀ n, (n+1)^10 ≤ l n (e 89)) :
    PolyCost (fun n => ((simStepP ginvTopP).map e).timeBoundT (l n)) 33 :=
  physical_clock e _ (preserves_of_preservesB (by decide +kernel)) l
    (bgg_step_clock S _ fits) ambient reference

theorem gsw_physical_clock {k} (S : ℕ) (e : Fin 132 ↪ Fin k) (l : ℕ → Fin k → ℕ)
    (fits : ∀ n, l n ∘ e ≤ bnd (cipherStepEnv S n) σStG2)
    (ambient : PolyCost (fun n => supB (l n)) 17)
    (reference : ∀ n, (n+1)^10 ≤ l n (e 89)) :
    PolyCost (fun n => ((simStepP ginvGswP).map e).timeBoundT (l n)) 33 :=
  physical_clock e _ (preserves_of_preservesB (by decide +kernel)) l
    (gsw_step_clock S _ fits) ambient reference

end AdvancedEncryption.RingBTVW.LayerProgram
