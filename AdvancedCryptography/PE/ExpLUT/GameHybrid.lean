import PE.ExpLUT.Game
import PE.ExpLUT.GameChain
import PE.Utils.Game.Challenge
import PE.Utils.Game.Mask

/-!
# The attribute-hiding game of an ExpLUT implementation, hybrid by hybrid

For an implementation whose algorithms have the laws `Laws` (`PE.ExpLUT.Game`) with the ExpLUT
encryption law (`encLaw` of the scheme with the coin laws `χs`, `χ`, `χfl`), a setup law `setupW`
within `εS` of the scheme's `setupLaw` with binary trapdoors, and a simulator law within `εU` of the
uniform ciphertext `ctU`, the game against an adversary admissible in both worlds is, at each index
(`advantage_le`):

* first (`game_eq_masked`), in each world, the lazy experiment with every authorized key query
  answered by the empty word (`Generic.Spec.mask`): the adversary is admissible in that world, so
  `bad` stays down and the two experiments are identical until bad (`Generic.obs_mask_of_noBad`).
  Admissibility is used only here; every later step holds for every adversary;
* in the real world (`real_close`) within `εS` of the experiment `gameV` of `PE.ExpLUT.GameChain`
  at `hyb0`: the setup law is changed once (`Generic.closeTo_runWith_setup_one`), the coins of the
  challenge are drawn with the secret (`Generic.runWith_eager_chal`, `encrypt_shift`), and the
  secret is read through `(x, mpk, ct₀)` (`Generic.runWith_comap`);
* in the ideal world (`ideal_close`) within `εS + εU` of `gameV` at `idealView`: the simulator's
  law is changed once (`Generic.closeTo_runWith_chal`), a uniform ciphertext absorbs the message
  (`ctU_shift`), then as in the real world;
* in between (`chain_real`, `chain_ideal`), the experiment run on a circular Ring-LWE instance
  `inst` through the reduction `red`, then through any `V'` within `εR` of `red` (one more
  statistical step on each side: the reduction's own coins).

So the advantage is at most `statLoss (εS + εR) εU εfl` plus the gap of the experiment at `V'`
between a real and a uniform instance.
-/

set_option linter.unusedSectionVars false

namespace AdvancedCryptography.ExpLUT

open SigabaNeo SigabaNeo.DSL SigabaNeo.Lattices Cslib Cslib.Probability AdvancedCryptography.PE
open scoped ENNReal

variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R] {S : Setting R} {Wb J Pos : Type}
  [Fintype Wb] [DecidableEq Wb] [Nonempty Wb] [Fintype J] [DecidableEq J] [Fintype Pos]
  [DecidableEq Pos]

variable (U : Universe) (P : FunctionClass U.Attr Bool) (pw : Bits)
  (encMPK : MPK S Wb J Pos → Bits) (encCT : Ciphertext S Wb J Pos → Bits)
  (setupW : PMF (MPK S Wb J Pos × MSK S Wb J Pos)) (keyW : MPK S Wb J Pos → P.Desc → PMF Bits)
  (simW : MPK S Wb J Pos → PMF (Ciphertext S Wb J Pos))
  (M : HelperMap S J) (w : ℕ) (half : R) (χs χ χfl : PMF R) (attrOf : U.Attr → Pos → ℕ)
  (msgOf : U.Msg → R)

/-- The encryption law of ExpLUT on the attribute `x` and the message `μ`. -/
noncomputable def encX (mpk : MPK S Wb J Pos) (x : U.Attr) (μ : U.Msg) :
    PMF (Ciphertext S Wb J Pos) :=
  encLaw S Wb J Pos χs χ χfl M w half mpk (attrOf x) (msgOf μ)

/-- The guess of the game read from the observable part of a run. -/
noncomputable def guessOf (o : Bits × Option U.Attr × Option U.Msg × Bool) : Bool :=
  o.1 == [true] && (o.2.1.isSome || (fromBits [true] : Option U.Attr).isSome)

/-- The word a reduction outputs for the observable part `o` of a run: the adversary's output if
the game reads it as a guess, the empty word otherwise. -/
noncomputable def outWord (o : Bits × Option U.Attr × Option U.Msg × Bool) : Bits :=
  if o.2.1.isSome || (fromBits [true] : Option U.Attr).isSome then o.1 else []

/-- Acceptance: the word `[true]`. -/
def accepts (w : Bits) : Bool := w == [true]

theorem accepts_outWord (o : Bits × Option U.Attr × Option U.Msg × Bool) :
    accepts (outWord U o) = guessOf U o := by
  unfold accepts outWord guessOf
  split <;> simp_all

theorem gObs_eq {Sig : Type} (r : Bits × Generic.GState U Sig) :
    (gObs U r).1 = guessOf U (Generic.obs r) := rfl

/-! ### The real world -/

/-- The setup law of the scheme, with binary trapdoors. -/
noncomputable abbrev setup0 : PMF (MPK S Wb J Pos × MSK S Wb J Pos) := setupLaw S Wb J Pos bitLaw

/-- The lazy challenger with the setup law `sv`, the simulator law `sw` and every authorized key
query answered by the empty word. -/
noncomputable abbrev lazyM (sv : PMF (MPK S Wb J Pos × MSK S Wb J Pos))
    (sw : MPK S Wb J Pos → PMF (Ciphertext S Wb J Pos)) (isReal : Bool) :
    Generic.Spec U (U.Attr × MPK S Wb J Pos × MSK S Wb J Pos) :=
  (lazySpec U P encMPK encCT sv keyW (encX U M w half χs χ χfl attrOf msgOf) sw isReal).mask
    Prod.fst

/-- The observable law of the masked lazy experiment against `A`. -/
noncomputable abbrev expM (sv : PMF (MPK S Wb J Pos × MSK S Wb J Pos))
    (sw : MPK S Wb J Pos → PMF (Ciphertext S Wb J Pos)) (isReal : Bool) (A : Program 3) :=
  (ProbOracleComp.runWith (Generic.oracle (lazyM U P encMPK encCT keyW M w half χs χ χfl attrOf
    msgOf sv sw isReal)) (A.runOracle pw) {}).map Generic.obs

/-- **The first step**: when `bad` stays down in the lazy experiment (the adversary is admissible in
this world, `admissible_iff`), masking the authorized key queries changes nothing. -/
theorem game_eq_masked (isReal : Bool) (A : Program 3)
    (hbad : ∀ r ∈ (expRun U P pw encMPK encCT setupW keyW (encX U M w half χs χ χfl attrOf msgOf)
      simW isReal A).support, r.2.bad = false) :
    (expRun U P pw encMPK encCT setupW keyW (encX U M w half χs χ χfl attrOf msgOf) simW isReal
        A).map Generic.obs =
      expM U P pw encMPK encCT keyW M w half χs χ χfl attrOf msgOf setupW simW isReal A :=
  (Generic.obs_mask_of_noBad _ Prod.fst (fun x σ hσ => by
    simp only [lazySpec, PMF.support_map, Set.mem_image] at hσ
    obtain ⟨v, -, rfl⟩ := hσ; rfl) (A.runOracle pw) hbad).symm

/-- The secret `(x, mpk, ct₀)` of `gameV` read from the eager secret `((x, mpk, msk), ct₀)`. -/
def readV (σc : (U.Attr × MPK S Wb J Pos × MSK S Wb J Pos) × Ciphertext S Wb J Pos) :
    U.Attr × MPK S Wb J Pos × Ciphertext S Wb J Pos := (σc.1.1, σc.1.2.1, σc.2)

/-- A masked lazy challenger whose challenge for `μ` is the shift by `μ` of a fresh `c ← cl σ` is,
seen through `obs`, the experiment `gameV` at the law of `(mpk, c)`. -/
theorem lazy_eq_gameV (isReal : Bool) (sw : MPK S Wb J Pos → PMF (Ciphertext S Wb J Pos))
    (cl : U.Attr × MPK S Wb J Pos × MSK S Wb J Pos → PMF (Ciphertext S Wb J Pos))
    (hchal : ∀ σ μ, (lazySpec U P encMPK encCT setup0 keyW (encX U M w half χs χ χfl attrOf msgOf)
      sw isReal).chal σ μ = (cl σ).map fun c => encCT (shiftCT half (msgOf μ) c))
    (A : Program 3) :
    expM U P pw encMPK encCT keyW M w half χs χ χfl attrOf msgOf setup0 sw isReal A =
      gameV U half msgOf encMPK encCT (keyOf U P keyW) (authOf U P) (A.runOracle pw)
        fun x => setup0.bind fun v => (cl (x, v)).map fun c => (v.1, c) := by
  rw [expM, Generic.runWith_eager_chal (lazyM U P encMPK encCT keyW M w half χs χ χfl attrOf
    msgOf setup0 sw isReal) cl (fun σ c μ => encCT (shiftCT half (msgOf μ) c)) hchal]
  unfold gameV
  rw [← Generic.runWith_comap (specV U half msgOf encMPK encCT (keyOf U P keyW) (authOf U P)
      fun x => setup0.bind fun v => (cl (x, v)).map fun c => (v.1, c)) (readV U)
    (A.runOracle pw) (Generic.eagerSpec (lazyM U P encMPK encCT keyW M w half χs χ χfl attrOf
      msgOf setup0 sw isReal) cl
      (fun σ c μ => encCT (shiftCT half (msgOf μ) c))).setup (fun x => ?_), PMF.map_comp]
  · rfl
  · simp only [Generic.eagerSpec, Generic.Spec.mask, lazySpec, specV, PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind setup0) (funext fun v => ?_)
    simp only [Function.comp_apply, PMF.map_comp]
    rfl

/-- The masked lazy real challenger with the scheme's setup is the experiment at `hyb0`. -/
theorem real_eq (sw : MPK S Wb J Pos → PMF (Ciphertext S Wb J Pos)) (A : Program 3) :
    expM U P pw encMPK encCT keyW M w half χs χ χfl attrOf msgOf setup0 sw true A =
      gameV U half msgOf encMPK encCT (keyOf U P keyW) (authOf U P) (A.runOracle pw)
        fun x => hyb0 M w half χs χ χfl (attrOf x) := by
  rw [lazy_eq_gameV U P pw encMPK encCT keyW M w half χs χ χfl attrOf msgOf true sw
    (fun σ => encLaw S Wb J Pos χs χ χfl M w half σ.2.1 (attrOf σ.1) 0) (fun σ μ => ?_) A]
  · rfl
  · simp only [lazySpec, ite_true, encX, encLaw, PMF.map_comp]
    congr 1
    funext r
    simp only [Function.comp_apply]
    rw [encrypt_shift]

/-- **The masked real game is the experiment at `hyb0`**, within the distance of the setup
laws. -/
theorem real_close {εS : ℝ≥0∞} (hS : CloseTo setupW setup0 εS) (A : Program 3) :
    CloseTo (expM U P pw encMPK encCT keyW M w half χs χ χfl attrOf msgOf setupW simW true A)
      (gameV U half msgOf encMPK encCT (keyOf U P keyW) (authOf U P) (A.runOracle pw)
        fun x => hyb0 M w half χs χ χfl (attrOf x)) εS := by
  have h1 := (Generic.closeTo_runWith_setup_one
    (lazyM U P encMPK encCT keyW M w half χs χ χfl attrOf msgOf setupW simW true)
    (fun x => setup0.map fun v => (x, v)) (fun x => hS.map _) (A.runOracle pw) {}).map
    Generic.obs
  rw [← real_eq U P pw encMPK encCT keyW M w half χs χ χfl attrOf msgOf simW A]
  exact h1

/-! ### The ideal world -/

/-- The masked lazy ideal challenger with the scheme's setup and a uniform ciphertext is the
experiment at `idealView`. -/
theorem ideal_eq (A : Program 3) :
    expM U P pw encMPK encCT keyW M w half χs χ χfl attrOf msgOf setup0 (fun _ => ctU S Wb J Pos)
        false A =
      gameV U half msgOf encMPK encCT (keyOf U P keyW) (authOf U P) (A.runOracle pw)
        fun _ => idealView := by
  rw [lazy_eq_gameV U P pw encMPK encCT keyW M w half χs χ χfl attrOf msgOf false _
    (fun _ => ctU S Wb J Pos) (fun σ μ => ?_) A]
  · rfl
  · simp only [lazySpec, Bool.false_eq_true, ite_false]
    conv_lhs => rw [← ctU_shift half (msgOf μ)]
    rw [PMF.map_comp]
    rfl

/-- **The masked ideal game is the experiment at `idealView`**, within the distances of the setup
laws and of the simulator's law. -/
theorem ideal_close {εS εU : ℝ≥0∞} (hS : CloseTo setupW setup0 εS)
    (hU : ∀ mpk, CloseTo (simW mpk) (ctU S Wb J Pos) εU) (A : Program 3) :
    CloseTo (gameV U half msgOf encMPK encCT (keyOf U P keyW) (authOf U P) (A.runOracle pw)
        fun _ => idealView)
      (expM U P pw encMPK encCT keyW M w half χs χ χfl attrOf msgOf setupW simW false A)
      (εS + εU) := by
  rw [← ideal_eq U P pw encMPK encCT keyW M w half χs χ χfl attrOf msgOf A]
  have h1 := (Generic.closeTo_runWith_setup_one
    (lazyM U P encMPK encCT keyW M w half χs χ χfl attrOf msgOf setup0 (fun _ => ctU S Wb J Pos)
      false)
    (fun x => setupW.map fun v => (x, v)) (fun x => hS.symm.map _) (A.runOracle pw) {}).map
    Generic.obs
  have h2 := (Generic.closeTo_runWith_chal
    (lazyM U P encMPK encCT keyW M w half χs χ χfl attrOf msgOf setupW (fun _ => ctU S Wb J Pos)
      false)
    (lazyM U P encMPK encCT keyW M w half χs χ χfl attrOf msgOf setupW simW false)
    rfl rfl rfl rfl (fun σ μ => (hU σ.2.1).symm.map encCT) (A.runOracle pw) {}).map Generic.obs
  exact h1.trans h2

/-! ### The advantage -/

theorem abs_prob_sub_le {α : Type} {μ ν : PMF α} {ε : ℝ≥0∞} (h : CloseTo μ ν ε) (hε : ε ≠ ⊤)
    (f : α → Bool) : |prob μ f - prob ν f| ≤ ε.toReal := by
  unfold prob
  exact CloseTo.abs_toReal_sub_le ENNReal.toReal_nonneg (by rwa [ENNReal.ofReal_toReal hε]) _

/-- The statistical part of the loss. -/
noncomputable def statLoss (εS εU εfl : ℝ≥0∞) : ℝ≥0∞ :=
  (εS + (delta1 S Wb Pos + εfl + deltaT S Wb)) + ((delta5 S Wb Pos + deltaT S Wb) + (εS + εU))

/-- The experiment run on an instance drawn from `D` through `V'`. -/
noncomputable abbrev onInst (A : Program 3) (D : PMF (CircInst S Wb J))
    (V' : U.Attr → CircInst S Wb J → PMF (MPK S Wb J Pos × Ciphertext S Wb J Pos)) :=
  D.bind fun inst => gameV U half msgOf encMPK encCT (keyOf U P keyW) (authOf U P)
    (A.runOracle pw) fun x => V' x inst

variable {U P pw encMPK encCT setupW keyW simW M w half χs χ χfl attrOf msgOf}

/-- **The advantage of an adversary admissible in both worlds** in the game of an implementation
with the laws `Laws` is at most the statistical loss plus the gap of the experiment through any
`V'` within `εR` of the reduction `red`, between a real and a uniform circular Ring-LWE
instance. -/
theorem advantage_le {impl : AImpl} {Sim : Program} {encMSK : MSK S Wb J Pos → Bits} {E : Ext}
    (hL : Laws U P impl Sim pw encMPK encMSK encCT setupW keyW
      (encX U M w half χs χ χfl attrOf msgOf) simW)
    (hE : E.advOps = 0) {A : Program 3} (hA : DistAdmissible (ahGame U P impl Sim pw) pw A E)
    {εS εU εfl εR : ℝ≥0∞} (hS : CloseTo setupW setup0 εS)
    (hU : ∀ mpk, CloseTo (simW mpk) (ctU S Wb J Pos) εU)
    (hflood : ∀ eb ∈ (iidLaw χ (BCol Wb S.τ)).support, ∀ zr : PrI S Pos → Wb → Bool,
      CloseTo ((floodLaw S Pos χfl).map (· + floodShift eb zr)) (floodLaw S Pos χfl) εfl)
    {V' : U.Attr → CircInst S Wb J → PMF (MPK S Wb J Pos × Ciphertext S Wb J Pos)}
    (hR : ∀ x inst, CloseTo (red M w χfl (attrOf x) inst) (V' x inst) εR)
    (hfin : statLoss (S := S) (Wb := Wb) (Pos := Pos) (εS + εR) εU εfl ≠ ⊤) :
    |advantage (ahGame U P impl Sim pw) pw A E| ≤
      (statLoss (S := S) (Wb := Wb) (Pos := Pos) (εS + εR) εU εfl).toReal +
        |prob (onInst U P pw encMPK encCT keyW half msgOf A (circReal S Wb J M χs χ) V')
            (guessOf U) -
          prob (onInst U P pw encMPK encCT keyW half msgOf A (circUnif S Wb J) V') (guessOf U)| := by
  have hR' : ∀ D : PMF (CircInst S Wb J),
      CloseTo (D.bind fun inst => gameV U half msgOf encMPK encCT (keyOf U P keyW) (authOf U P)
          (A.runOracle pw) fun x => red M w χfl (attrOf x) inst)
        (onInst U P pw encMPK encCT keyW half msgOf A D V') εR := fun D =>
    CloseTo.bind_right _ fun inst _ => gameV_close U half msgOf encMPK encCT (keyOf U P keyW)
      (authOf U P) (A.runOracle pw) fun x => hR x inst
  have hr := ((real_close U P pw encMPK encCT setupW keyW simW M w half χs χ χfl attrOf msgOf hS
    A).trans (chain_real U half msgOf encMPK encCT (keyOf U P keyW) (authOf U P) M w χs χ χfl attrOf
      (A.runOracle pw) hflood)).trans (hR' _)
  have hi := ((hR' (circUnif S Wb J)).symm.trans (chain_ideal U half msgOf encMPK encCT
    (keyOf U P keyW) (authOf U P) M w χfl attrOf (A.runOracle pw))).trans
    (ideal_close U P pw encMPK encCT setupW keyW simW M w half χs χ χfl attrOf msgOf hS hU A)
  unfold statLoss at hfin ⊢
  have e1 : εS + (delta1 S Wb Pos + εfl + deltaT S Wb) + εR =
      εS + εR + (delta1 S Wb Pos + εfl + deltaT S Wb) := by ring
  have e2 : εR + (delta5 S Wb Pos + deltaT S Wb) + (εS + εU) =
      delta5 S Wb Pos + deltaT S Wb + (εS + εR + εU) := by ring
  rw [e1] at hr
  rw [e2] at hi
  have h1 : (εS + εR + (delta1 S Wb Pos + εfl + deltaT S Wb)) ≠ ⊤ := fun h => hfin (by simp [h])
  have h2 : (delta5 S Wb Pos + deltaT S Wb + (εS + εR + εU)) ≠ ⊤ := fun h => hfin (by simp [h])
  have br := abs_prob_sub_le hr h1 (guessOf U)
  have bi := abs_prob_sub_le hi h2 (guessOf U)
  rw [ENNReal.toReal_add h1 h2]
  have hbad (b : Bool) := (admissible_iff E hL hE b A).mp (by cases b; exact hA.2; exact hA.1)
  have e : ∀ b, Prog.guessProb (ahGame U P impl Sim pw) pw A b E =
      prob (expM U P pw encMPK encCT keyW M w half χs χ χfl attrOf msgOf setupW simW b A)
        (guessOf U) := by
    intro b
    rw [guessProb_eq E hL hE b A, ← game_eq_masked U P pw encMPK encCT setupW keyW simW M w half
      χs χ χfl attrOf msgOf b A (hbad b), prob_map]
    rfl
  unfold advantage
  rw [e, e]
  have := abs_sub_le
    (prob (expM U P pw encMPK encCT keyW M w half χs χ χfl attrOf msgOf setupW simW true A)
      (guessOf U))
    (prob (onInst U P pw encMPK encCT keyW half msgOf A (circReal S Wb J M χs χ) V') (guessOf U))
    (prob (expM U P pw encMPK encCT keyW M w half χs χ χfl attrOf msgOf setupW simW false A)
      (guessOf U))
  have := abs_sub_le
    (prob (onInst U P pw encMPK encCT keyW half msgOf A (circReal S Wb J M χs χ) V') (guessOf U))
    (prob (onInst U P pw encMPK encCT keyW half msgOf A (circUnif S Wb J) V') (guessOf U))
    (prob (expM U P pw encMPK encCT keyW M w half χs χ χfl attrOf msgOf setupW simW false A)
      (guessOf U))
  linarith

end AdvancedCryptography.ExpLUT
