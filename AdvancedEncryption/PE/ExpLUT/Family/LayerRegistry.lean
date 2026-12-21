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

The problem `GrowingBranchingPE` registers circular Ring-LWE along its own schedule
`Growing.circularParameters`; it is this family's `latticeParameters`. -/

theorem jList_eq (S n : ℕ) : jList (dimensions (address S) n) =
    Growing.helperIndices (2 ^ (address S + 1 + 2 * (n + 1).log2)) (address S) := by
  unfold jList Growing.helperIndices
  congr 1
  funext j
  simp only [jhE, finProdFinEquiv_symm_apply]
  show gGen _ _ ^ je (dimensions (address S) n) (j.divNat, j.modNat) = _
  congr 1
  unfold je
  simp only [Fin.ext_iff, Fin.modNat, Fin.divNat, Fin.val_zero]
  rfl

theorem latticeParameters_eq (S n : ℕ) : latticeParameters S n = Growing.circularParameters S n := by
  unfold latticeParameters circParamsD Growing.circularParameters
  rw [jList_eq]
  rfl

/-- A premise on the problem's circular Ring-LWE at the identity size and this family's strength
is this family's premise. -/
theorem premise_holds_iff (S : ℕ) : (premise S).Holds ↔
    Hard (fun i => Growing.circularRingLWE.problem S (Subst.identity.eval i)) premiseStrength := by
  have e : ∀ n, (assumptions ()).problem S n = Growing.circularRingLWE.problem S n := fun n => by
    show (CircularRingLWE.Game (latticeParameters S n)).problem =
      (CircularRingLWE.Game (Growing.circularParameters S n)).problem
    rw [latticeParameters_eq]
  unfold Premise.Holds
  simp only [premise, registry, Registry.of, e]

end AdvancedEncryption.ExpLUT.LayerFamily
