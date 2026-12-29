import PE.ExpLUT.WideCorrect
import PE.ExpLUT.WideLoss

/-!
# The adaptive transcript for packed wide digits

We work directly with the two exact-sampling masked games. The observable
transcript contains the output, selected attribute and message, and bad flag.
The proof compares both laws to one and the same oracle program on a single
registered instance. The word encoders see only the retained coordinates.

This is a distribution theorem. A timed reduction and a circuit realizing
the new word laws are separate obligations.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Wide

open SigabaNeo SigabaNeo.DSL SigabaNeo.Lattices Cslib Cslib.Probability AdvancedCryptography.PE
open AdvancedCryptography.PE.BranchingProgram Dim Samplers Predicate Bounds
open scoped ENNReal

variable (S κ : ℕ)

local instance : Nonempty (Wb (dims S κ)) :=
  ⟨⟨0, by
    show 0 < mbar S κ
    have := sixteen_le_unit S κ
    unfold mbar
    omega⟩⟩

abbrev Key := KCol (Wb (dims S κ)) (Jh (dims S κ)) (scheme S κ).τ (scheme S κ).E.W →
  Rg (dims S κ)

def ideal (p : PKWire S κ) (F : BP (Pos κ)) : PMF (Key S κ) :=
  (idealKeyLaw (outerSet S κ) (trimmed S κ) (outer_mem S κ) (decompose S κ)
    (helpers S κ) (PublicRow.expand (helpers S κ) p) F).map keyOfOutput

theorem real_issued {v : PK S κ × SK S κ} (hv : v ∈ (initLaw S κ).support) (F : BP (Pos κ)) :
    keyGenLaw (outerSet S κ) (trimmed S κ) (outer_mem S κ) (decompose S κ) (helpers S κ)
      (PublicRow.expandSecret (helpers S κ) (PublicRow.secret v.2)) F =
      ideal S κ (PublicRow.pack v.1) F :=
  PublicRow.real_key (outerSet S κ) (trimmed S κ) (outer_mem S κ) (decompose S κ)
    (helpers S κ) (roundtrip S κ) (χT := χT S κ) hv F
    (cover S κ (realTrap v.2.T) (trap_shift S κ v.2.T
      (fun w c => bitLaw_short S κ _ ((mem_support_setupLaw hv).2.2 w c))))

variable (P : FunctionClass (Growing.Attribute κ) Bool) (pw : Bits)
  (encPK : PKWire S κ → Bits) (encCT : CTWire S κ → Bits)
  (keyW : PKWire S κ → P.Desc → PMF Bits)
  (A : Program 3)

def transcript (real : Bool) :=
  expM (Growing.univ κ) P pw (encPK ∘ PublicRow.pack) (encCT ∘ PublicRow.data)
    (keyW ∘ PublicRow.pack) (helpers S κ) S (half (dims S κ)) (χs S κ) (χe S κ) (χfl S κ)
    attr (msgR (dims S κ)) (initLaw S κ)
    (fun _ => ctU (scheme S κ) (Wb (dims S κ)) (Jh (dims S κ)) (Pos κ)) real A

def replay (D : PMF Bits) :=
  onInst (Growing.univ κ) P pw (encPK ∘ PublicRow.pack) (encCT ∘ PublicRow.data)
    (keyW ∘ PublicRow.pack) (half (dims S κ)) (msgR (dims S κ)) A
    (D.map (readInstance S κ)) (fun x => red (helpers S κ) S (χfl S κ) (attr x))

def errReal : ℝ≥0∞ :=
  delta1 (scheme S κ) (Wb (dims S κ)) (Pos κ) + lossFlood S κ +
    deltaT (scheme S κ) (Wb (dims S κ))

def errIdeal : ℝ≥0∞ :=
  delta5 (scheme S κ) (Wb (dims S κ)) (Pos κ) + deltaT (scheme S κ) (Wb (dims S κ))

theorem adaptive (hκ : 1 ≤ κ) :
    CloseTo (transcript S κ P pw encPK encCT keyW A true)
      (replay S κ P pw encPK encCT keyW A (CircularRingLWE.realLaw (Bridge.circP (dims S κ))))
      (errReal S κ) ∧
    CloseTo (replay S κ P pw encPK encCT keyW A (CircularRingLWE.idealLaw (Bridge.circP (dims S κ))))
      (transcript S κ P pw encPK encCT keyW A false) (errIdeal S κ) ∧
    errReal S κ + errIdeal S κ ≤ ((2 : ℝ≥0∞) ^ κ)⁻¹ := by
  have er := real_eq (Growing.univ κ) P pw (encPK ∘ PublicRow.pack) (encCT ∘ PublicRow.data)
    (keyW ∘ PublicRow.pack) (helpers S κ) S (half (dims S κ)) (χs S κ) (χe S κ) (χfl S κ)
    attr (msgR (dims S κ)) (fun _ => ctU (scheme S κ) (Wb (dims S κ)) (Jh (dims S κ)) (Pos κ)) A
  have ei := ideal_eq (Growing.univ κ) P pw (encPK ∘ PublicRow.pack) (encCT ∘ PublicRow.data)
    (keyW ∘ PublicRow.pack) (helpers S κ) S (half (dims S κ)) (χs S κ) (χe S κ) (χfl S κ)
    attr (msgR (dims S κ)) A
  refine ⟨?_, ?_, ?_⟩
  · unfold transcript initLaw replay
    unfold χT
    rw [instance_real, er]
    exact chain_real (Growing.univ κ) (half (dims S κ)) (msgR (dims S κ))
      (encPK ∘ PublicRow.pack) (encCT ∘ PublicRow.data)
      (keyOf (Growing.univ κ) P (keyW ∘ PublicRow.pack)) (authOf (Growing.univ κ) P)
      (helpers S κ) S (χs S κ) (χe S κ) (χfl S κ) attr (A.runOracle pw) (flood_at S κ)
  · unfold transcript initLaw replay
    unfold χT
    rw [instance_ideal, ei]
    exact chain_ideal (Growing.univ κ) (half (dims S κ)) (msgR (dims S κ))
      (encPK ∘ PublicRow.pack) (encCT ∘ PublicRow.data)
      (keyOf (Growing.univ κ) P (keyW ∘ PublicRow.pack)) (authOf (Growing.univ κ) P)
      (helpers S κ) S (χfl S κ) attr (A.runOracle pw)
  · have h := statLoss_le_flood S κ hκ (εS := 0) (εU := 0) (by simp) (by simp)
    simp only [statLoss, zero_add, add_zero] at h
    exact h

end AdvancedCryptography.ExpLUT.Wide
