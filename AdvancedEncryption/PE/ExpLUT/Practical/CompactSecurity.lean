import PE.ExpLUT.Practical.Instances
import PE.ExpLUT.Practical.Schedule
import PE.ExpLUT.Practical.Reduction

namespace AdvancedEncryption.ExpLUT.Practical.Compact

open SigabaNeo Cslib
noncomputable section

def smallNoisySchedule := schedule smallNoisyInstance
def calendarSchedule := schedule calendarInstance
def smallNoisyRegistry := PracticalRegistry smallNoisySchedule
def calendarRegistry := PracticalRegistry calendarSchedule

/-- Both concrete schedules use valid challenge symbols and issue one
key that rejects both attributes. -/
theorem calendar_admissible (b : Bool) :
    (∀ t, attr calendar b t < calendar.alphabet) ∧ query (attr calendar b 0) = 1 :=
  admissible calendar (by decide +kernel) (by decide +kernel) b

theorem smallNoisy_admissible (b : Bool) :
    (∀ t, attr smallNoisy b t < smallNoisy.alphabet) ∧ query (attr smallNoisy b 0) = 1 :=
  admissible smallNoisy (by decide +kernel) (by decide +kernel) b

/-- Two branches of Figure 3 with the same simulated endpoint. Each
branch pays for H0/H1, the two practical transitions, the circular
reduction and H4/H5. This finite statement does not postulate asymptotic
hardness of a frozen benchmark. -/
theorem selective_gain (x : Instance) (n bits : ℕ)
    (H0 : Bool → PMF (List Bool)) (H5 : PMF (List Bool))
    (D : Machine) (B R : Bool → Machine) (e f : Bool → ℝ)
    (bridge : ∀ b, Alignment (schedule x) b n (H0 b) H5 D (B b) (R b) (e b) (f b))
    (hard : ∀ b r, PE.PointwiseHard (edge (schedule x) b n r) bits) :
    let loss := fun b => (e b)^2 + (B b).cost / (2:ℝ)^bits +
      (B b).cost / (2:ℝ)^bits + (R b).cost / (2:ℝ)^bits + (f b)^2
    (Problem.decision (H0 false) (H0 true)).gain D ≤ 10 * (loss false + loss true) := by
  intro loss
  have branch (b : Bool) : (D.acceptProb (H0 b) - D.acceptProb H5)^2 ≤ 5 * loss b := by
    have bound (r : Relaxation) (M : Machine) :
        (edge (schedule x) b n r).gain M ≤ M.cost / (2:ℝ)^bits := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hard b r M
    apply (hybrid_gain _ _ _ (bridge b)).trans
    unfold loss
    gcongr <;> apply bound
  rw [Problem.gain]
  linarith only [branch false, branch true,
    sq_nonneg (D.acceptProb (H0 false) + D.acceptProb (H0 true) - 2 * D.acceptProb H5)]

end
end AdvancedEncryption.ExpLUT.Practical.Compact
