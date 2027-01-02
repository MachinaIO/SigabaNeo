import PE.Utils.Game.Correctness
import PE.ExpLUT.MP12.Finite
import PE.ExpLUT.Words
import CslibFrontier.Probability.PMF.Uniform

/-!
# Correctness from the ExpLUT circuit laws

At positive indices all supported Gaussian keys satisfy the equation
and the coefficient bound. This gives zero decryption failure for
authorized inputs. The problem only requires an inverse growth bound.
-/

namespace AdvancedCryptography.ExpLUT.Correct

open AdvancedCryptography.PE.Game

open SigabaNeo.Primitives SigabaNeo.Lattices

open SigabaNeo SigabaNeo.DSL Cslib Cslib.Probability AdvancedCryptography.PE
open AdvancedCryptography.PE.BranchingProgram Dim Samplers Predicate Bounds Arch
open scoped ENNReal

set_option maxRecDepth 6000
set_option maxHeartbeats 900000

variable {S : ℕ} (hS : 0 < S)

private theorem decrypt_at (D : Dims) {κ K f : ℕ}
    (F : BP (Pos κ)) (hF : F.WF (setting D).E.W) (x : Pos κ → ℕ)
    (hx : ∀ i, x i < F.nsym) (hFx : F.eval x = 0)
    (μ : Bool) (mpk : MPKt D κ) (key : Keyt D)
    (hk : ValidKey (helperMap D) mpk F key) (hs : ∀ i, cnorm (key i) ≤ K)
    (hmargin : 4 * (corrBound (setting D) (Wb D) (Jh D) F.T 16 (2^f) K + 1) + 2 < D.q)
    (χs χe χfl : PMF (Rg D))
    (he : ∀ a ∈ χe.support, cnorm a ≤ 16) (hfl : ∀ a ∈ χfl.support, cnorm a ≤ 2^f)
    (c : CTt D κ)
    (hc : c ∈ (encLaw (setting D) (Wb D) (Jh D) (Pos κ) χs χe χfl
      (helperMap D) F.w (half D) mpk x (msgR D μ)).support) :
    decrypt (decodeD D) (helperMap D) mpk F key c = μ := by
  obtain ⟨r, hr, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp hc
  have hcoins := coinBounds_of_mem_support (normD D) he hfl hr
  exact decrypt_correct_of_bounds (lemma8D D) (helperMap D) (half D) mpk F hF rfl
    x hx hFx (msgR D μ) r (by have := two_le_gfac D; omega) hcoins key hk
    (show RowBnd (normD D) key K from hs) _ μ (decodeD_ok D μ _ hmargin)

/-- Pointwise correctness on the joint support of the four algorithms. -/
theorem decrypt_of_support {t : ℕ} (F : LayeredProgram (Symbol w8) S t)
    (x : Growing.Attribute (t + 1)) (hauth : Growing.output hS (t + 1) F x = false)
    (μ : Bool) (v : MPKt (dims S (t + 1)) (t + 1) × MSKt (dims S (t + 1)) (t + 1))
    (hv : v ∈ (setupLaw (setting (dims S (t + 1))) (Wb (dims S (t + 1)))
      (Jh (dims S (t + 1))) (Pos (t + 1)) (χT S (t + 1))).support)
    (k : Keyt (dims S (t + 1))) (hk : k ∈
      (MP12.realLaw (dims S (t + 1)) (MP12.level S (t + 1)) v.2 (bp hS F)).support)
    (c : CTt (dims S (t + 1)) (t + 1))
    (hc : c ∈ (encLaw (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1)))
      (Pos (t + 1)) (χs S (t + 1)) (χe S (t + 1)) (χfl S (t + 1))
      (helperMap (dims S (t + 1))) S (half (dims S (t + 1))) v.1 (attr x)
      (msgR (dims S (t + 1)) μ)).support) :
    decrypt (decodeD (dims S (t + 1))) (helperMap (dims S (t + 1))) v.2.mpk (bp hS F) k c = μ := by
  obtain ⟨hkey, hs⟩ := (MP12.realLaw_spec S (t + 1) (bp hS F) hv).1 k hk
  rw [(mem_support_setupLaw hv).1]
  exact decrypt_at (dims S (t + 1)) (bp hS F) (bp_wf hS F) (attr x) (attr_lt_nsym hS F x)
    ((eval_bp_eq_zero_iff hS F x).mpr hauth) μ v.1 k hkey hs
    (decryption_margin S (t + 1) le_rfl) _ _ _ (cbd_short S (t + 1)) (flood_short S (t + 1)) c hc

/-- The event of an incorrect decryption has zero probability when every supported
triple of setup, key and ciphertext gives the right message. -/
theorem no_failure {U : Universe} [DecidableEq U.Msg] {α β γ δ : Type}
    {ν : PMF (α × β)} {key : α × β → PMF γ} {enc : α × β → PMF δ}
    {dec : α × β → γ → δ → U.Msg} {μ : U.Msg}
    (h : ∀ v ∈ ν.support, ∀ k ∈ (key v).support, ∀ c ∈ (enc v).support, dec v k c = μ) :
    corrLaw (U := U) ν key enc dec μ false = 0 := by
  rw [_root_.PMF.apply_eq_zero_iff]
  intro hf
  simp only [corrLaw, _root_.PMF.mem_support_bind_iff, _root_.PMF.mem_support_map_iff] at hf
  obtain ⟨v,hv,k,hk,c,hc,hbad⟩ := hf
  simp [h v hv k hk c hc] at hbad

/-! ### The laws of the algorithms -/

variable (impl : AImpl) (t : ℕ)

/-- Every output of `setup` is an output of the scheme's `Setup`. -/
def SuppOK (ν : PMF (MPK (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1)))
    (Pos (t + 1)) × MSK (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1))) (Pos
    (t + 1)))) : Prop :=
  ∀ v ∈ ν.support, v ∈ (setupLaw (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S
      (t + 1))) (Pos (t + 1)) (χT S (t + 1))).support

/-- `setup` outputs the words of `(mpk, msk) ← ν`. -/
def SetupOK (ν : PMF (MPK (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1)))
    (Pos (t + 1)) × MSK (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1))) (Pos
    (t + 1)))) : Prop :=
  impl.run PredicateEncryption.Alg.setup (pwOf (t + 1)) [] =
    ν.map fun v => [mpkWord (dims S (t + 1)) v.1, mskWord (dims S (t + 1)) v.2]

/-- `keyGen` on a master secret key word and a table word: a Gaussian preimage, output the
secret key word `skWord msk.mpk k`. -/
def KeyGenOK : Prop :=
  ∀ (msk : MSK (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1))) (Pos
      (t + 1))) (F : Growing.Program S (t + 1)),
    impl.run PredicateEncryption.Alg.keyGen (pwOf (t + 1))
        [mskWord (dims S (t + 1)) msk, Growing.tableWord hS (t + 1) F] =
      (MP12.realLaw (dims S (t + 1)) (MP12.level S (t + 1)) msk (bp hS (F : LayeredProgram
              (Symbol w8) S t))).map fun k =>
        [skWord (dims S (t + 1)) msk.mpk k]

/-- `enc` of `μ` for `x` under the word of a public key: `encLaw`. -/
def EncOK : Prop :=
  ∀ (mpk : MPK (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1))) (Pos
      (t + 1))) (x : Growing.Attribute (t + 1)) (μ : Bool),
    impl.run PredicateEncryption.Alg.enc (pwOf (t + 1))
        [mpkWord (dims S (t + 1)) mpk, Growing.encAttribute (t + 1) x, [μ]] =
      (encLaw (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1))) (Pos (t + 1))
          (χs S (t + 1)) (χe S (t + 1))
          (χfl S (t + 1)) (helperMap (dims S (t + 1))) S (half (dims S (t + 1))) mpk (attr x) (msgR
              (dims S (t + 1)) μ)).map fun c =>
        [ctWord (dims S (t + 1)) c]

/-- `dec` on a secret key word, a table word and a ciphertext word: the bit `decrypt`. -/
def DecOK : Prop :=
  ∀ (mpk : MPK (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1))) (Pos
      (t + 1))) (k : KCol (Wb (dims S (t + 1))) (Jh (dims S (t + 1))) (setting (dims S
      (t + 1))).τ (setting (dims S (t + 1))).E.W → Rg (dims S (t + 1)))
    (F : Growing.Program S (t + 1)) (ct : Ciphertext (setting (dims S (t + 1))) (Wb (dims S
        (t + 1))) (Jh (dims S (t + 1))) (Pos (t + 1))),
    impl.run PredicateEncryption.Alg.dec (pwOf (t + 1))
        [skWord (dims S (t + 1)) mpk k, Growing.tableWord hS (t + 1) F, ctWord (dims S
            (t + 1)) ct] =
      PMF.pure [[decrypt (decodeD (dims S (t + 1))) (helperMap (dims S (t + 1))) mpk
        (bp hS (F : LayeredProgram (Symbol w8) S t)) k ct]]

/-- **The laws of an implementation at the index `t + 1`**, at the dimensions `D = dims S (t + 1)`,
with the law `ν` of the outputs of `setup`. (A conjunction, not a structure: the positivity check of
a structure would normalize the ring types at the concrete dimensions.) -/
def CLaws (ν : PMF (MPK (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1))) (Pos
    (t + 1)) × MSK (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S
    (t + 1))) (Pos (t + 1)))) : Prop :=
  SuppOK t ν ∧ SetupOK impl t ν ∧ KeyGenOK hS impl t ∧ EncOK (S := S) impl t ∧
    DecOK hS impl t

/-- The predicate class of the problem at the width `S`. -/
abbrev Pred (S : ℕ) (hS : 0 < S) (κ : ℕ) : FunctionClass (Growing.univ κ).Attr Bool :=
  Growing.BranchingPrograms S hS κ

/-- **Correctness at a positive index from the laws.** -/
theorem prLe_of_laws {ops : ℕ} {impl : AImpl} {t : ℕ}
    {ν : PMF (MPK (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1))) (Pos
        (t + 1)) × MSK (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S
        (t + 1))) (Pos (t + 1)))} (hL : CLaws hS impl t ν)
    (E : Ext) (hE : E.advOps = 0) (input : Bits) :
    PrLe ops (corrGame (Growing.univ (t + 1)) (Pred S hS (t + 1)) impl (pwOf (t + 1))) input E
      ((2 : ℝ) ^ (t + 1))⁻¹ := by
  have hε : ((2 : ℝ≥0∞) ^ (t + 1))⁻¹.toReal = ((2 : ℝ) ^ (t + 1))⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_pow]; rfl
  rw [← hε]
  refine prLe_corr (dU := instDecidableEqBool) E hE (ENNReal.inv_ne_top.mpr
      (pow_ne_zero _ two_ne_zero)) ?_ input
  intro x F μ hF
  have hauth : Growing.output hS (t + 1) F x = false := by
    simpa [Pred, Growing.BranchingPrograms] using hF
  refine ⟨_, _, _, _, ν, mpkWord (dims S (t + 1)), mskWord (dims S (t + 1)), fun v k => skWord
      (dims S (t + 1)) v.2.mpk k,
    ctWord (dims S (t + 1)),
    fun v => MP12.realLaw (dims S (t + 1)) (MP12.level S (t + 1)) v.2 (bp hS (F : LayeredProgram (Symbol w8) S t)),
    fun v => encLaw (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1))) (Pos
        (t + 1)) (χs S (t + 1))
      (χe S (t + 1)) (χfl S (t + 1)) (helperMap (dims S (t + 1))) S (half (dims S
          (t + 1))) v.1 (attr x)
      (msgR (dims S (t + 1)) μ),
    fun v k c => decrypt (decodeD (dims S (t + 1))) (helperMap (dims S (t + 1))) v.2.mpk
      (bp hS (F : LayeredProgram (Symbol w8) S t)) k c,
    hL.2.1, fun v _ => hL.2.2.1 v.2 F, fun v _ => hL.2.2.2.1 v.1 x μ,
    fun v _ k _ c _ => hL.2.2.2.2 v.2.mpk k F c, ?_⟩
  refine le_of_eq_of_le (@no_failure (Growing.univ (t + 1)) instDecidableEqBool _ _ _ _ _ _ _ _ _ ?_) bot_le
  exact fun v hv => decrypt_of_support hS F x hauth μ v (hL.1 v hv)

/-- **The requirement `correctness growth(2^κ)`** for a family of implementations with the laws
`CLaws` at every positive index. -/
theorem correctness_of_laws (impl : ℕ → AImpl)
    (hL : ∀ t, ∃ ν, CLaws hS (impl (t + 1)) t ν) (t₂ : Size .bound)
    (I : ℕ → OracleImpl (Oracle.join []).ops) :
    (PredicateEncryption (fun κ => (Growing.univ κ).Attr) (fun κ => (Growing.univ κ).Msg)
        (Pred S hS) (growth(2 ^ κ)) t₂ []).prop
      PredicateEncryption.Req.correctness (Oracle.join []) impl I := by
  rw [correctness_iff]
  refine prLeInv_of_pow fun t => ?_
  obtain ⟨ν, h⟩ := hL t
  exact prLe_of_laws hS h _ rfl _

end AdvancedCryptography.ExpLUT.Correct
