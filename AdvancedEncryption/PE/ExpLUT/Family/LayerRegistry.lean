import PE.ExpLUT.Family.LayerParameters
import PE.ExpLUT.Prog.Circular
import PE.GrowingBranchingProblem

namespace AdvancedEncryption.ExpLUT.LayerFamily

open SigabaNeo SigabaNeo.Lattices Prog PE.BranchingProgram

/-- The shape fixes the number of states. The circular Ring-LWE instance shares
the ring, modulus, plain samples and helper indices of the indexed setup. -/
noncomputable def latticeParameters (S n : ℕ) : CircularRingLWE.Params :=
  circParamsD (dimensions (address S) n)

def premiseStrength : Growth := ⟨7, 1, 0, by decide, Or.inl (by decide)⟩

noncomputable def assumptions (_ : Unit) : Assumption :=
  CircularRingLWE.decision latticeParameters (fun _ => premiseStrength)

noncomputable abbrev registry := Registry.of assumptions

def premise (S : ℕ) : Premise registry := ⟨(), S, Subst.identity, premiseStrength⟩

theorem premise_valid (S : ℕ) : (premise S).Valid (Registry.initial assumptions) := by
  change premiseStrength.covers Subst.identity premiseStrength
  decide +kernel

theorem pointwise_budget (S : ℕ) (h : (premise S).Holds) :
    ∀ᶠ n in Filter.atTop, PE.PointwiseHard ((assumptions ()).problem S n) (6*n) := by
  unfold Premise.Holds at h
  simp only [premise, registry, Registry.of, Subst.eval_identity] at h
  exact PE.eventually_pointwiseHard h 6 (by decide) (by decide)

/-! ### The problem's assumption

The problem `GrowingBranchingPE` registers circular Ring-LWE along schedules its submissions choose;
this family's premise is its premise at the schedule `problemSchedule`. -/

/-- This family's parameters with its strength, as a shape of the problem's circular Ring-LWE. -/
noncomputable def problemSchedule (S : ℕ) : Growing.Schedule CircularRingLWE.Params :=
  ⟨latticeParameters S, premiseStrength⟩

/-- A premise on the problem's circular Ring-LWE at `problemSchedule`, at the identity size and
this family's strength, is this family's premise. -/
theorem premise_holds_iff (S : ℕ) : (premise S).Holds ↔
    Hard (fun i => Growing.circularRingLWE.problem (problemSchedule S) (Subst.identity.eval i))
      premiseStrength := by
  unfold Premise.Holds
  simp only [premise, registry, Registry.of]
  rfl

end AdvancedEncryption.ExpLUT.LayerFamily
