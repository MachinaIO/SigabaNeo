import SigabaNeoStd.Machines.Prog.WeightedPolynomial
import SigabaNeoStd.Machines.Prog.LoopCostLower
import PE.Impl.RingBTVW.FamilySetupCost
import PE.Impl.RingBTVW.Params.FamilyDegrees

namespace AdvancedEncryption.RingBTVW.Family
open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Sym SigabaNeo.Tape.XProg
open AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.RingBTVW.Prog.TightS
private def weights : List ℕ := [0,4,2,2,6,0,2,2,0,0]
private abbrev setupParameters (n : ℕ) :=
  [0, degree n, modulusBits n, digits n, columns n, 2^16, modulusBits n, modulusBits n, 64, nA]

private theorem setupDegrees : Degrees setupParameters weights :=
  .cons (PolyCost.const _) <| .cons ringUpper <| .cons widthUpper <| .cons digitsUpper <|
  .cons columnsUpper <| .cons (PolyCost.const _) <| .cons widthUpper <| .cons widthUpper <|
  .cons (PolyCost.const _) <| .cons (PolyCost.const _) .nil

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem detBound {ρ : ℕ → List ℕ} (h : Degrees ρ weights) :
    PolyCost (fun n => detCostT (ρ n)) 32 := by
  unfold detCostT appT' frT' bnd
  apply PolyCost.weaken
  · with_reducible
      repeat' first | exact h.polyCost _ | exact PolyCost.const _
                    | apply PolyCost.add | apply PolyCost.mul
  · decide +kernel

/-- An explicit upper degree for the compiled setup clock on the family. -/
theorem setup_clock_degree : PolyCost (fun n => ((machines n).setup).time) 32 := by
  let det := detBound setupDegrees
  have env := setupDegrees
  have ringBound := ringUpper
  have widthBound := widthUpper
  have digitBound := digitsUpper
  have columnBound := columnsUpper
  apply PolyCost.mono (g := fun n => setupF (degree n) (modulusBits n) (digits n)
    (columns n) (2^16) (modulusBits n) (modulusBits n) 64 (samplerFactor n) (samplerFactor n) nA)
  · unfold setupF lxB countT tCoin samplerFactor
    dsimp only
    apply PolyCost.weaken
    · with_reducible
        repeat' first | exact det | exact env.polyCost _ | assumption | exact PolyCost.const _
                      | apply PolyCost.add | apply PolyCost.mul | apply PolyCost.pow
    · decide +kernel
  · intro n
    have h := time_setupMP_le_setupF (digit_capacity n) (config n) (sampler n) (2^16)
      (modulusBits n) nInS_le_2_16 (Nat.one_le_two_pow) (sampler_threshold n) (sampler_linear n)
    rw [sampler_width, sampler_scratch] at h
    exact h

open SigabaNeo.Encode SigabaNeo.Tape.Prog AdvancedEncryption.PE

/-- A counted loop pays for its counter even in its first round. -/
private theorem coinsSquare (n : ℕ) (l : Fin 7 → ℕ) :
    n^2 ≤ XProg.timeBoundT (coinsF n) l := by
  let p := XProg.natP (3:Fin 7) 4 n
  let l' := p.lenBoundT l
  have fit : Fits (fun _ => []) l := fun _ => Nat.zero_le _
  have mem : Function.update (fun _ : Fin 7 => []) 3 (List.replicate n false) ∈
      (p.law (fun _ => [])).support := by
    rw [show p = _ from rfl, XProg.law_natP (by decide) n _ rfl]
    simp
  have lower := p.lenBoundT_spec l _ fit _ mem 3
  simp only [Function.update_self, List.length_replicate] at lower
  have hh := XProg.loop_square_lower 4 (XProg.coinAp 0 2) (Function.update l' (4:Fin 7) (l' 3))
  rw [Function.update_self] at hh
  have hl : n^2 ≤ (l' 3)^2 := Nat.pow_le_pow_left lower 2
  apply (hl.trans hh).trans
  change _ ≤ _ + ((_ + _) + _)
  exact ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _)

theorem setup_clock_lower (n : ℕ) :
    n^32 ≤ ((machines n).setup).time := by
  let N := degree n
  let K := modulusBits n
  let k := digits n
  let b := nBj (N := N) (digit_capacity n)
  have h : n^16 ≤ b := by
    have hs := Nat.pow_le_pow_left (index_le n) 16
    have hw : modulusBits n ≤ digits n := by unfold digits; omega
    have h1 : (128 * scale n)^16 ≤ (degree n)^2 * modulusBits n * (modulusBits n)^3 := by
      rw [degree_eq,modulusBits_eq]; ring_nf; omega
    have h2 := Nat.mul_le_mul_left ((degree n)^2 * modulusBits n) (Nat.pow_le_pow_left hw 3)
    apply (hs.trans (h1.trans h2)).trans
    change _ ≤ nBj _
    rw [TightS.nBj_eq]
    change _ ≤ 8 * ((degree n)^2 * modulusBits n * (digits n)^3 * 128)
    omega
  have h2 : n^32 ≤ b^2 := by simpa only [←pow_mul] using Nat.pow_le_pow_left h 2
  apply h2.trans
  change _ ≤ _ + (_ + (_ + (_ + (_ + (XProg.timeBoundT (coinsF b) _ + _))))) + _
  apply le_trans _ (Nat.le_add_right ..)
  iterate 5 apply le_trans _ (Nat.le_add_left ..)
  exact (coinsSquare b _).trans (Nat.le_add_right ..)

/-- The compiled setup clock has tight polynomial degree 32. -/
theorem tight_setup_clock : TightCost (fun n => ((machines n).setup).time) (.polynomial 32 (by decide)) := by
  apply TightCost.of_polynomial _ (setup_clock_degree.costLe (by decide)) 1
  exact Filter.Eventually.of_forall fun n => by
    rw [one_mul]
    convert (show (n : ℝ)^32 ≤ (((machines n).setup).time : ℝ) from by
      exact_mod_cast setup_clock_lower n) using 1
    norm_num

end AdvancedEncryption.RingBTVW.Family
