import PE.ExpLUT.WideBoxes
import PE.ExpLUT.PackedFail
import PE.ExpLUT.WideRegistry

/-!
# Correctness of packed wide-digit encryption

The experiment uses the problem's growing layered programs, its byte
attributes and one-bit messages. The failure probability includes rejection
of a single key generation attempt. Only the packed data enter the receiver.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Wide

open SigabaNeo.Lattices Cslib Dim Samplers Predicate Bounds AdvancedCryptography.PE.BranchingProgram
open scoped ENNReal

variable (S κ : ℕ)

abbrev PK := MPK (scheme S κ) (Wb (dims S κ)) (Jh (dims S κ)) (Pos κ)
abbrev SK := MSK (scheme S κ) (Wb (dims S κ)) (Jh (dims S κ)) (Pos κ)
abbrev CT := Ciphertext (scheme S κ) (Wb (dims S κ)) (Jh (dims S κ)) (Pos κ)
abbrev PKWire := PublicRow.Public (scheme S κ) (Wb (dims S κ)) (Jh (dims S κ)) (Pos κ)
abbrev SKWire := PublicRow.Private (scheme S κ) (Wb (dims S κ)) (Jh (dims S κ)) (Pos κ)
abbrev CTWire := PublicRow.Payload (scheme S κ) (Wb (dims S κ)) (Jh (dims S κ)) (Pos κ)

def initLaw : PMF (PK S κ × SK S κ) :=
  setupLaw (scheme S κ) (Wb (dims S κ)) (Jh (dims S κ)) (Pos κ) (χT S κ)

def packedSetup : PMF (PKWire S κ × SKWire S κ) := (initLaw S κ).map PublicRow.pair

def challenge (p : PKWire S κ) (x : Pos κ → ℕ) (μ : Bool) : PMF (CTWire S κ) :=
  ((encCoinsLaw (scheme S κ) (Wb (dims S κ)) (Jh (dims S κ)) (Pos κ)
    (χs S κ) (χe S κ) (χfl S κ)).map PublicRow.randomness).map
      (PublicRow.send (helpers S κ) S (half (dims S κ)) p x (msgR (dims S κ) μ))

def attempt (v : PKWire S κ × SKWire S κ) (F : BP (Pos κ)) (x : Pos κ → ℕ) (μ : Bool) :
    PMF Bool :=
  let p := PublicRow.expand (helpers S κ) v.1
  (keyLaw (outerSet S κ) (trimmed S κ) (outer_mem S κ) (decompose S κ) (helpers S κ)
    p F (realTrap v.2.2)).bind fun o =>
      (challenge S κ v.1 x μ).map fun c =>
        decide (decrypt (decodeD (dims S κ)) (helpers S κ) p F (keyOfOutput o)
          (PublicRow.restore c) = μ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
theorem fail_at {v : PK S κ × SK S κ} (hv : v ∈ (initLaw S κ).support)
    (F : BP (Pos κ)) (hF : F.WF (scheme S κ).E.W) (hT : F.T ≤ κ) (hw : F.w = S)
    (x : Pos κ → ℕ) (hx : ∀ i, x i < F.nsym) (hFx : F.eval x = 0) (μ : Bool) :
    attempt S κ (PublicRow.pair v) F x μ false ≤ ((2 : ℝ≥0∞) ^ κ)⁻¹ := by
  obtain ⟨-, htrap, hbin⟩ := mem_support_setupLaw hv
  have ht := trap_shift S κ v.2.T fun w c => bitLaw_short S κ _ (hbin w c)
  have good := PublicRow.real_good (helpers S κ) v.1 F v.2.T htrap
  have h := PublicRow.trial_le (χs := χs S κ) (χ := χe S κ) (χfl := χfl S κ)
    (Bχ := 16) (Bfl := 2 ^ floodBits S κ) (K := 2 ^ (boxBits S κ - 1))
    (norm S κ) (lemma8 S κ) (helpers S κ)
    (half (dims S κ)) v.1 F hF hw x hx hFx (msgR (dims S κ) μ)
    (by have := factor_lower S κ; omega)
    (cbd_short S κ) (flood_short S κ) (outerSet S κ) (trimmed S κ) (outer_mem S κ) (decompose S κ) (roundtrip S κ)
    (realTrap v.2.T) good (cover S κ (realTrap v.2.T) ht) (trimmed_short S κ) (digit_short S κ) (decodeD (dims S κ)) μ
    (fun e he => decodeD_ok (dims S κ) μ _ (margin S κ hT) e he)
  exact h.trans (reject_le S κ (helpers S κ) (PublicRow.key (helpers S κ) v.1) F (realTrap v.2.T) ht)

theorem fail {F : BP (Pos κ)} (hF : F.WF (scheme S κ).E.W) (hT : F.T ≤ κ) (hw : F.w = S)
    (x : Pos κ → ℕ) (hx : ∀ i, x i < F.nsym) (hFx : F.eval x = 0) (μ : Bool) :
    ((packedSetup S κ).bind fun v => attempt S κ v F x μ) false ≤ ((2 : ℝ≥0∞) ^ κ)⁻¹ := by
  rw [packedSetup, PMF.bind_map, PMF.bind_apply]
  calc ∑' v, _ ≤ ∑' v, initLaw S κ v * ((2 : ℝ≥0∞) ^ κ)⁻¹ := by
        refine tsum_le_tsum fun v => ?_
        by_cases hv : v ∈ (initLaw S κ).support
        · exact mul_le_mul_right (fail_at S κ hv F hF hT hw x hx hFx μ) _
        · simp [(PMF.apply_eq_zero_iff _ _).mpr hv]
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The exact attribute and predicate family of the original problem, for
every positive index and an arbitrary positive width. -/
theorem growing {S : ℕ} (hS : 0 < S) {t : ℕ} (F : LayeredProgram (Symbol w8) S t)
    (x : Growing.Attribute (t + 1)) (hauth : Growing.output hS (t + 1) F x = false) (μ : Bool) :
    ((packedSetup S (t + 1)).bind fun v => attempt S (t + 1) v (bp hS F) (attr x) μ) false ≤
      ((2 : ℝ≥0∞) ^ (t + 1))⁻¹ :=
  fail S (t + 1) (bp_wf hS F) le_rfl rfl (attr x) (attr_lt_nsym hS F x)
    ((eval_bp_eq_zero_iff hS F x).mpr hauth) μ

end AdvancedCryptography.ExpLUT.Wide
