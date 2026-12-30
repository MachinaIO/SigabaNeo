import PE.ExpLUT.CorrectGame
import PE.ExpLUT.Bounds.Correct
import PE.ExpLUT.Words
import CslibFrontier.Probability.PMF.Uniform

/-!
# Correctness from the laws of the algorithms on the scheme's words

For a family of implementations of `PredicateEncryption` without oracles whose algorithms, at every
positive index `κ = t + 1` and dimensions `D = dims S κ`, have the laws `CLaws` on the words of
`PE.ExpLUT.Words`:

* `setup` outputs the words of `(mpk, msk) ← ν` for some law `ν` whose support lies in the support
  of the scheme's `setupLaw` with the trapdoor law `χT` (the circuit draws its uniform ring elements
  from `unifRingLaw`, so `ν` is not `setupLaw` itself);
* `keyGen` on a master secret key word and a table word: `keyGenLaw` (one try of box rejection,
  the zero key on an abort), output `skWord msk.mpk k`;
* `enc`: `encLaw`; `dec` on a well-formed input: the bit `decrypt` with `decodeD`;

the requirement `correctness growth(2^κ)` holds (`correctness_of_laws`). The failure bound is
`correct_fail_le` of `PE.ExpLUT.Bounds.Correct` averaged over `ν` instead of `setupLaw`
(`fail_le_of_supp`): its proof only uses that the outputs of `Setup` are in the support of
`setupLaw`. An authorized input is `P.eval F x = !Growing.output F x = true`, i.e. output `false`,
the hypothesis of `decrypt_fail_le_at`. At `κ = 0` nothing is assumed: the bound `1 = 2^{−0}`
always holds.
-/

namespace AdvancedCryptography.ExpLUT.Correct

open SigabaNeo.Primitives

open SigabaNeo SigabaNeo.DSL Cslib Cslib.Probability AdvancedCryptography.PE
open AdvancedCryptography.PE.BranchingProgram Dim Samplers Predicate Bounds Arch
open scoped ENNReal

set_option maxRecDepth 100000

variable {S : ℕ} (hS : 0 < S)

/-! ### The failure bound over any law of `Setup` within the support of `setupLaw` -/

section Fail

variable {t : ℕ} (F : LayeredProgram (Symbol w8) S t) (x : Growing.Attribute (t + 1))

/-- **Correctness over a law of `Setup` supported in `setupLaw`**: for an authorized pair and every
message, one key and one ciphertext decrypt to `μ` except with probability at most `2^{−κ}`. -/
theorem fail_le_of_supp (hauth : Growing.output hS (t + 1) F x = false) (μ : Bool)
    (ν : PMF (MPK (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1))) (Pos
        (t + 1)) ×
      MSK (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1))) (Pos (t + 1))))
    (hν : ∀ v ∈ ν.support, v ∈ (setupLaw (setting (dims S (t + 1))) (Wb (dims S (t + 1)))
      (Jh (dims S (t + 1))) (Pos (t + 1)) (χT S (t + 1))).support) :
    (ν.bind fun v =>
      (keyLaw (Big S (t + 1)) (Small S (t + 1)) (Big_nonempty S (t + 1)) (dec S (t + 1))
          (helperMap (dims S (t + 1))) v.1 (bp hS F) (realTrap v.2.T)).bind fun o =>
        (encLaw (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1))) (Pos (t + 1))
            (χs S (t + 1)) (χe S (t + 1)) (χfl S (t + 1)) (helperMap (dims S (t + 1))) S
            (half (dims S (t + 1))) v.1 (attr x) (msgR (dims S (t + 1)) μ)).map fun ct =>
          decide (decrypt (decodeD (dims S (t + 1))) (helperMap (dims S (t + 1))) v.1 (bp hS F)
            (keyOfOutput o) ct = μ)) false ≤ ((2 : ℝ≥0∞) ^ (t + 1))⁻¹ := by
  rw [_root_.PMF.bind_apply]
  refine (tsum_le_tsum (g := fun v => ν v * ((2 : ℝ≥0∞) ^ (t + 1))⁻¹) fun v => ?_).trans_eq
    (by rw [ENNReal.tsum_mul_right, _root_.PMF.tsum_coe, one_mul])
  by_cases hv : v ∈ ν.support
  · exact mul_le_mul' le_rfl (decrypt_fail_le_at hS F x hauth μ v (hν v hv))
  · simp [(_root_.PMF.apply_eq_zero_iff _ _).mpr hv]

end Fail

/-- `keyGenLaw` followed by a computation that reads the public key of `msk` is `keyLaw` with the
real trapdoor followed by the same computation on `keyOfOutput`, at any public key equal to
`msk.mpk` (generic, so that no instance is synthesized at concrete dimensions). -/
theorem keyGenLaw_bind {R : Type} [CommRing R] [DecidableEq R] {St : Setting R} {Wb J Pos : Type}
    [Fintype Wb] [Fintype J] (Big Small : Finset (PIdx Wb J St.τ St.E.W → R)) (hBig : Big.Nonempty)
    (dec : (Fin St.E.W → R) → ZIdx St.τ St.E.W → R) (M : HelperMap St J) (msk : MSK St Wb J Pos)
    (mpk : MPK St Wb J Pos) (h : msk.mpk = mpk) (F : BP Pos)
    (G : (KCol Wb J St.τ St.E.W → R) → MPK St Wb J Pos → PMF Bool) :
    (keyGenLaw Big Small hBig dec M msk F).bind (fun k => G k msk.mpk) =
      (keyLaw Big Small hBig dec M mpk F (realTrap msk.T)).bind (fun o => G
          (keyOfOutput o) mpk) := by
  subst h
  rw [keyGenLaw, _root_.PMF.bind_map]
  rfl

/-- **Outputs of `Setup`**: `setup r` is in the support of `setupLaw` as soon as the entries of the
trapdoor of the coins `r` are in the support of `χT` (the other coins are uniform in `setupLaw`).
Generic, so that no instance is synthesized at concrete dimensions. -/
theorem setup_mem_support_setupLaw {R : Type} [CommRing R] [Fintype R] {St : Setting R}
    {Wb J Pos : Type} [Fintype Wb] [DecidableEq Wb] [Fintype J] [DecidableEq J] [Fintype Pos]
    [DecidableEq Pos] (χT : PMF R) (r : SetupCoins St Wb J Pos)
    (hT : ∀ w c, r.T w c ∈ χT.support) : setup r ∈ (setupLaw St Wb J Pos χT).support := by
  rw [setupLaw, _root_.PMF.mem_support_map_iff]
  refine ⟨r, ?_, rfl⟩
  obtain ⟨Abar, T, B2, H, a, A0, Ain, Aaut, d⟩ := r
  simp only [setupCoinsLaw, _root_.PMF.mem_support_bind_iff, _root_.PMF.mem_support_map_iff]
  have hu {α : Type} [Fintype α] [Nonempty α] (x : α) :
      x ∈ (Cslib.Probability.PMF.uniformOfFintype α).support :=
    Cslib.Probability.PMF.mem_support_uniformOfFintype x
  refine ⟨Abar, hu _, T, ?_, B2, hu _, H, hu _, a, hu _, A0, hu _, Ain, hu _, Aaut, hu _, d, hu _,
    rfl⟩
  exact (Cslib.Probability.PMF.mem_support_pi_iff _ _).mpr fun w =>
    (Cslib.Probability.PMF.mem_support_pi_iff _ _).mpr fun c => hT w c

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

/-- `keyGen` on a master secret key word and a table word: one try of `keyGenLaw`, output the
secret key word `skWord msk.mpk k`. -/
def KeyGenOK : Prop :=
  ∀ (msk : MSK (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1))) (Pos
      (t + 1))) (F : Growing.Program S (t + 1)),
    impl.run PredicateEncryption.Alg.keyGen (pwOf (t + 1))
        [mskWord (dims S (t + 1)) msk, Growing.tableWord hS (t + 1) F] =
      (keyGenLaw (Big S (t + 1)) (Small S (t + 1)) (Big_nonempty S (t + 1)) (dec S (t + 1))
          (helperMap (dims S (t + 1))) msk (bp hS (F : LayeredProgram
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
    fun v => keyGenLaw (Big S (t + 1)) (Small S (t + 1)) (Big_nonempty S (t + 1)) (dec S (t + 1))
      (helperMap (dims S (t + 1))) v.2 (bp hS (F : LayeredProgram (Symbol w8) S t)),
    fun v => encLaw (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1))) (Pos
        (t + 1)) (χs S (t + 1))
      (χe S (t + 1)) (χfl S (t + 1)) (helperMap (dims S (t + 1))) S (half (dims S
          (t + 1))) v.1 (attr x)
      (msgR (dims S (t + 1)) μ),
    fun v k c => decrypt (decodeD (dims S (t + 1))) (helperMap (dims S (t + 1))) v.2.mpk
      (bp hS (F : LayeredProgram (Symbol w8) S t)) k c,
    hL.2.1, fun v _ => hL.2.2.1 v.2 F, fun v _ => hL.2.2.2.1 v.1 x μ,
    fun v _ k _ c _ => hL.2.2.2.2 v.2.mpk k F c, ?_⟩
  -- The experiment is the scheme's, with `msk.mpk = mpk` on the support of `Setup`.
  refine le_of_eq_of_le ?_ (fail_le_of_supp hS F x hauth μ ν hL.1)
  unfold corrLaw
  refine congrArg (fun P : PMF Bool => P false) ?_
  refine PMF.bind_congr_on_support _ _ _ fun v hv => ?_
  dsimp only
  have hmpk : v.2.mpk = v.1 := (mem_support_setupLaw (hL.1 v hv)).1
  exact keyGenLaw_bind _ _ _ _ _ v.2 v.1 hmpk (bp hS F) fun k m =>
    (encLaw (setting (dims S (t + 1))) (Wb (dims S (t + 1))) (Jh (dims S (t + 1))) (Pos (t + 1))
      (χs S (t + 1)) (χe S (t + 1)) (χfl S (t + 1)) (helperMap (dims S (t + 1))) S
      (half (dims S (t + 1))) v.1 (attr x) (msgR (dims S (t + 1)) μ)).map fun c =>
        @decide (@Eq Bool (decrypt (decodeD (dims S (t + 1))) (helperMap (dims S (t + 1))) m
          (bp hS F) k c) μ) (instDecidableEqBool _ _)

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
