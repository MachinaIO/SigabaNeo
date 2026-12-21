import PE.RingBTVW.Registry
import PE.RingBTVW.LayerNoise
import PE.GrowingBranchingProblem

namespace AdvancedEncryption.RingBTVW.LayerProgram

open SigabaNeo SigabaNeo.Lattices Family PE.BranchingProgram

inductive Hybrid where
  | three | five
  deriving DecidableEq

/-- Both hybrids use the indexed ring of the encryption machine. Hybrid five
also uses its number of public columns. -/
def latticeParameters (shape : ℕ × Hybrid) (n : ℕ) : RingLWE.Params :=
  let m := parameterIndex shape.1 n
  match shape.2 with
  | .three => params3 (degree m) (2^modulusBits m) (digits m) (.cbd 16)
  | .five => params5 (degree m) (2^modulusBits m) (digits m) (Fin (columns m)) (.cbd 16)

def premiseStrength : Growth := ⟨8, 1, 0, by decide, Or.inl (by decide)⟩

noncomputable def assumptions (_ : Unit) : Assumption :=
  RingLWE.decision latticeParameters (fun _ => premiseStrength)

noncomputable abbrev registry := Registry.of assumptions

def premise (S : ℕ) (j : Hybrid) : Premise registry := ⟨(), (S,j), Subst.identity, premiseStrength⟩

theorem premise_valid (S : ℕ) (j : Hybrid) :
    (premise S j).Valid (Registry.initial assumptions) := by
  change premiseStrength.covers Subst.identity premiseStrength
  decide +kernel

theorem pointwise_budget (S : ℕ) (j : Hybrid) (h : (premise S j).Holds) :
    ∀ᶠ n in Filter.atTop, PE.PointwiseHard (decisionProblem (latticeParameters (S,j) n)) (7*n) := by
  change Hard (fun n => decisionProblem (latticeParameters (S,j) (Subst.identity.eval n))) premiseStrength at h
  simp only [Subst.eval_identity] at h
  exact PE.eventually_pointwiseHard h 7 (by decide) (by decide)

/-! ### The problem's assumptions

The problem `GrowingBranchingPE` registers decision Ring-LWE along its own schedules
`Growing.ringLWEShortParameters` and `Growing.ringLWELongParameters`; they are this family's
`latticeParameters` of hybrids three and five. -/

theorem card_col (k : ℕ) : Fintype.card (Fresh.Col k) = 2 * k := by simp [Fresh.Col]

theorem card_idx5 (c k : ℕ) : Fintype.card (Idx5 (Fin c) k) = c + 2 * k + 2 * k + 1 := by
  simp [Idx5, Fresh.Col]; ring

theorem latticeParameters_three (S n : ℕ) :
    latticeParameters (S, .three) n = Growing.ringLWEShortParameters S n := by
  simp only [latticeParameters, params3, card_col]
  rfl

theorem latticeParameters_five (S n : ℕ) :
    latticeParameters (S, .five) n = Growing.ringLWELongParameters S n := by
  simp only [latticeParameters, params5, card_idx5]
  rfl

/-- A premise on the problem's Ring-LWE with few samples at the identity size and this family's
strength is this family's premise of hybrid three. -/
theorem premise_three_iff (S : ℕ) : (premise S .three).Holds ↔
    Hard (fun i => Growing.ringLWEShort.problem S (Subst.identity.eval i)) premiseStrength := by
  have e : ∀ n, (assumptions ()).problem (S, .three) n = Growing.ringLWEShort.problem S n :=
    fun n => by
      show (RingLWE.Game (latticeParameters (S, .three) n)).problem =
        (RingLWE.Game (Growing.ringLWEShortParameters S n)).problem
      rw [latticeParameters_three]
  show Hard (fun i => (assumptions ()).problem (S, .three) (Subst.identity.eval i)) premiseStrength ↔ _
  simp only [e]

/-- The same for the problem's Ring-LWE with many samples and hybrid five. -/
theorem premise_five_iff (S : ℕ) : (premise S .five).Holds ↔
    Hard (fun i => Growing.ringLWELong.problem S (Subst.identity.eval i)) premiseStrength := by
  have e : ∀ n, (assumptions ()).problem (S, .five) n = Growing.ringLWELong.problem S n :=
    fun n => by
      show (RingLWE.Game (latticeParameters (S, .five) n)).problem =
        (RingLWE.Game (Growing.ringLWELongParameters S n)).problem
      rw [latticeParameters_five]
  show Hard (fun i => (assumptions ()).problem (S, .five) (Subst.identity.eval i)) premiseStrength ↔ _
  simp only [e]

end AdvancedEncryption.RingBTVW.LayerProgram
