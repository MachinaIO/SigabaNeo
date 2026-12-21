import PE.RingBTVW.LayerRowAnswer
import PE.RingBTVW.LayerRowAuthorization
import PE.RingBTVW.Prog.Lift
import PE.Utils.Game.HandlersPCost

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids

open SigabaNeo SigabaNeo.Tape PE.Generic PE.BranchingProgram Family Fresh RingBTVW.Prog

variable (S t : ℕ) (hS : 0 < S) (j : Step)
local notation "n" => (t+1)
local notation "m" => (parameterIndex S n)
local notation "cfg" => (config m (predicateBound S n))
local notation "sample" => (Rows S n j × Rows S n j)

private noncomputable abbrev publicWidth := fixLen (publicCodec n (digit_capacity m) cfg)

/-- One selection program handles every pair of challenge rows for the chosen hybrid. -/
def SelectsRows (setup : XProg 634) : Prop :=
  ∀ (z : sample) (x : Growing.Attribute n),
    setup.law (io2 (R := 632) (rowWord S n j z) (Growing.encAttribute n x) []) =
      (selectRows S t j z x).map fun v => io2 (R := 632) ((selectedCodec S t).enc v) [] []

/-- The five handler components have a single tape layout. The sample indexes
the specification and its input invariant; all five programs are uniform in the sample. -/
noncomputable def selectedComps (setup : XProg 634) (wf : setup.WF)
    (law : SelectsRows S t j setup) (z : sample) :
    Comps 632 (selectedCodes S t hS) (selectedOracle S t hS j z)
      (fun _ => selectRows S t j z) (· = rowWord S n j z) (fun _ => True) where
  setupP := setup
  pubP := liftP (by decide : 1 ≤ 632) (.prog (readPublic (publicWidth S t)))
  keyP := .prog (selectedKeyProgram S t)
  authP := liftP (by decide : 2 ≤ 632) (.prog (Authorization.program S n))
  chalP := liftP (by decide : 5 ≤ 632) (selectedChallenge S t)
  wf_setup := wf
  wf_pub := wf_liftP _ (show (readPublic (publicWidth S t)).WF from ⟨Tape.Prog.wf_moveFront ..,trivial,trivial⟩)
  wf_key := selectedKey_wf S t
  wf_auth := wf_liftP _ (Authorization.program_cert S n).1
  wf_chal := wf_liftP _ (wf_chalBodyP ..)
  law_setup := by rintro _ x rfl; exact law z x
  ok_setup := by intros; trivial
  law_pub := by intro v _; exact law_liftP_pure _ (selected_public_law S t v)
  law_key := by intro v w _; exact selectedKey_law S t v.2 v.1.1 v.1.2 w
  law_auth := by intro w x; exact law_liftP_pure _ (Authorization.selected_auth_law S t hS j z x w)
  law_chal := by
    intro v μ _
    change _ = (PMF.pure (shiftedView S t μ v.1.2)).map _
    rw [PMF.pure_map]
    exact law_liftP_pure _ (selected_challenge_law S t v μ)

theorem selected_long_keys (z : sample) :
    LongKeys (selectedOracle S t hS j z) (fun _ => True) (predicateBound S n) [] := by
  classical
  constructor
  · intro v w _ hw
    change KeyWitness.answer v.2 v.1.1 w = _
    simp [KeyWitness.answer,KeyWitness.rawAnswer,Nat.not_le_of_gt (TableFront.prep_long hS hw)]
  · intro w x hw
    change decide (PE.Authorized (U := Growing.univ S hS n) (linearUseParams n)
      (implementation S hS n) w x) = false
    rw [decide_eq_false_iff_not,authorized_iff_registers hS x w]
    exact fun h => (Nat.not_le_of_gt (TableFront.prep_long hS hw)) h.1

/-- The same compiled routines serve every sample. Only the logical oracle and the
initial-state invariant mention the pair of input rows. -/
theorem selected_handles (setup : XProg 634) (wf : setup.WF) (law : SelectsRows S t j setup)
    (ref z : sample) (A : Machine 3)
    (bounds : CompBoundsP (selectedComps S t hS j setup wf law z) (predicateBound S n) (rowBits S n j)) :
    let cd := selectedCodes S t hS
    let K := predicateBound S n
    let W := rowBits S n j
    HandlesP A (handlersP cd (selectedComps S t hS j setup wf law ref) K [] W)
      (oracleW (selectedOracle S t hS j z) (fun _ => selectRows S t j z)) cd.encState
      (InvS (· = rowWord S n j z) W (fun _ => True))
      (handlerQ0 bounds []) (handlerQ1 cd K []) (Decryption.inputBound S n hS) := by
  let pub := publicCodec n (digit_capacity m) cfg
  let key := keyEnc cfg
  let cipher := Encryption.ciphertextCodec (digit_capacity m) cfg n
  have lengths : fixLen pub + fixLen key ≤ Decryption.inputBound S n hS ∧
      fixLen cipher ≤ Decryption.inputBound S n hS := by
    dsimp only [Decryption.inputBound,Decryption.publicWidth,pub,key,cipher]
    omega
  apply handlesP (selectedComps S t hS j setup wf law z) _ [] (selected_long_keys S t hS j z) bounds
  · intro v _
    exact ((pub.length v.1.1).le.trans (Nat.le_add_right ..)).trans lengths.1
  · intro v w _ hw sk hsk
    change sk ∈ (KeyWitness.answer v.2 v.1.1 w).support at hsk
    unfold KeyWitness.answer KeyWitness.rawAnswer at hsk
    split at hsk
    · rw [PMF.mem_support_map_iff] at hsk
      obtain ⟨o,_,rfl⟩ := hsk
      rw [List.length_append]
      exact (Nat.add_le_add (pub.length v.1.1).le (key.length _).le).trans lengths.1
    · rw [PMF.mem_support_pure_iff] at hsk
      subst hsk
      exact Nat.zero_le _
  · exact Nat.zero_le _
  · intro v μ _ ct hct
    change ct ∈ (PMF.pure (shiftedView S t μ v.1.2)).support at hct
    rw [PMF.mem_support_pure_iff] at hct
    subst ct
    exact (cipher.length _).le.trans lengths.2

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids
