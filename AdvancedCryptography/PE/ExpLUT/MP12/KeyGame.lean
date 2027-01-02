import PE.ExpLUT.MP12.KeyDistance

/-!
# The attribute-hiding game of an implementation whose key law reads the secret

`advantage_le` of `PE.ExpLUT.GameHybrid` for an implementation whose `keyGen` has a law
`keyS (mpk, msk) C` of the whole secret (`KLaws` of `PE.Utils.Game.AttributeHiding`), as a Gaussian sampler run
with the trapdoor, within `εK` of a law `keyW mpk C` of the public key on the support of the
setup and the predicates that do not authorize the attribute.

* `gameK_eq_masked`, `guessProb_eq_expK`: in each world, the game against an adversary admissible
  in that world is the masked lazy experiment `expK` with the key law `keyS`
  (`guessProbK_eq`, `admissibleK_iff`, `Generic.obs_mask_of_noBad`);
* `expM_real_close`, `expM_ideal_close`: the masked lazy experiments with the public key law
  `keyW` are within the statistical loss of the experiment on a real and on a uniform circular
  Ring-LWE instance through any `V'` within `εR` of `red`. No implementation and no admissibility
  is involved;
* `expK_gap_le`: the gap of the experiments `expK` of the two worlds, through
  `expM_close_secretKey` on each side: the statistical loss, `2 · A.cost · εK`, and the gap of the
  experiment with the key law `keyW` between a real and a uniform instance;
* `advantage_le_secretKey`: the same bound for the advantage of an adversary admissible in both
  worlds.
-/

set_option linter.unusedSectionVars false

open SigabaNeo.Probability

namespace AdvancedCryptography.ExpLUT.MP12

open AdvancedCryptography.PE.Game

open SigabaNeo SigabaNeo.DSL SigabaNeo.Lattices Cslib Cslib.Probability AdvancedCryptography.PE
open scoped ENNReal

variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R] {S : Setting R} {Wb J Pos : Type}
  [Fintype Wb] [DecidableEq Wb] [Nonempty Wb] [Fintype J] [DecidableEq J] [Fintype Pos]
  [DecidableEq Pos]

variable {U : Universe} {P : FunctionClass U.Attr Bool} {pw : Bits}
  {encMPK : MPK S Wb J Pos → Bits} {encCT : Ciphertext S Wb J Pos → Bits}
  {setupW : PMF (MPK S Wb J Pos × MSK S Wb J Pos)}
  {keyS : MPK S Wb J Pos × MSK S Wb J Pos → P.Desc → PMF Bits}
  {keyW : MPK S Wb J Pos → P.Desc → PMF Bits}
  {simW : MPK S Wb J Pos → PMF (Ciphertext S Wb J Pos)}
  {M : HelperMap S J} {w : ℕ} {half : R} {χs χ χfl : PMF R} {attrOf : U.Attr → Pos → ℕ}
  {msgOf : U.Msg → R}

/-! ### The game is the masked experiment -/

/-- **Masking**, for a key law of the secret: when `bad` stays down in the lazy experiment, it is
the masked lazy experiment `expK`. -/
theorem gameK_eq_masked (isReal : Bool) (A : Program 3)
    (hbad : ∀ r ∈ (expRunK U P pw encMPK encCT setupW keyS (encX U M w half χs χ χfl attrOf msgOf)
      simW isReal A).support, r.2.bad = false) :
    (expRunK U P pw encMPK encCT setupW keyS (encX U M w half χs χ χfl attrOf msgOf) simW isReal
        A).map Generic.obs =
      expK U P pw encMPK encCT M w half χs χ χfl attrOf msgOf (fun σ => keyOf U P keyS σ.2) setupW
        simW isReal A :=
  (Generic.obs_mask_of_noBad _ Prod.fst (fun x σ hσ => by
    simp only [lazySpecK, PMF.support_map, Set.mem_image] at hσ
    obtain ⟨v, -, rfl⟩ := hσ; rfl) (A.runOracle pw) hbad).symm

/-- **The guess probability of the game** in the world `b`, against an adversary admissible in
that world, is that of the masked lazy experiment with the key law of the implementation. -/
theorem guessProb_eq_expK {impl : AImpl} {Sim : Program} {encMSK : MSK S Wb J Pos → Bits} {E : Ext}
    (hL : KLaws U P impl Sim pw encMPK encMSK encCT setupW keyS
      (encX U M w half χs χ χfl attrOf msgOf) simW)
    (hE : E.advOps = 0) (b : Bool) {A : Program 3}
    (hA : (ahGame U P impl Sim pw b).Admissible pw A E) :
    Prog.guessProb (ahGame U P impl Sim pw) pw A b E =
      prob (expK U P pw encMPK encCT M w half χs χ χfl attrOf msgOf (fun σ => keyOf U P keyS σ.2)
        setupW simW b A) (guessOf U) := by
  rw [guessProbK_eq E hL hE b A, ← gameK_eq_masked b A ((admissibleK_iff E hL hE b A).mp hA),
    prob_map]
  rfl

/-! ### The experiments with a public key law -/

section Chain

variable {εS εU εfl εR : ℝ≥0∞}
  {V' : U.Attr → CircInst S Wb J → PMF (MPK S Wb J Pos × Ciphertext S Wb J Pos)}

/-- **The masked real experiment is the experiment on a real instance** through `V'`, within the
setup, the real half of the chain and the coins of the reduction. -/
theorem expM_real_close (hS : CloseTo setupW setup0 εS)
    (hflood : ∀ eb ∈ (iidLaw χ (BCol Wb S.τ)).support, ∀ zr : PrI S Pos → Wb → Bool,
      CloseTo ((floodLaw S Pos χfl).map (· + floodShift eb zr)) (floodLaw S Pos χfl) εfl)
    (hR : ∀ x inst, CloseTo (red M w χfl (attrOf x) inst) (V' x inst) εR) (A : Program 3) :
    CloseTo (expM U P pw encMPK encCT keyW M w half χs χ χfl attrOf msgOf setupW simW true A)
      (onInst U P pw encMPK encCT keyW half msgOf A (circReal S Wb J M χs χ) V')
      (εS + (delta1 S Wb Pos + εfl + deltaT S Wb) + εR) :=
  ((real_close U P pw encMPK encCT setupW keyW simW M w half χs χ χfl attrOf msgOf hS A).trans
    (chain_real U half msgOf encMPK encCT (keyOf U P keyW) (authOf U P) M w χs χ χfl attrOf
      (A.runOracle pw) hflood)).trans
    (CloseTo.bind_right _ fun inst _ => gameV_close U half msgOf encMPK encCT (keyOf U P keyW)
      (authOf U P) (A.runOracle pw) fun x => hR x inst)

/-- **The experiment on a uniform instance** through `V'` **is the masked ideal experiment**,
within the coins of the reduction, the ideal half of the chain, the setup and the simulator. -/
theorem expM_ideal_close (hS : CloseTo setupW setup0 εS)
    (hU : ∀ mpk, CloseTo (simW mpk) (ctU S Wb J Pos) εU)
    (hR : ∀ x inst, CloseTo (red M w χfl (attrOf x) inst) (V' x inst) εR) (A : Program 3) :
    CloseTo (onInst U P pw encMPK encCT keyW half msgOf A (circUnif S Wb J) V')
      (expM U P pw encMPK encCT keyW M w half χs χ χfl attrOf msgOf setupW simW false A)
      (εR + (delta5 S Wb Pos + deltaT S Wb) + (εS + εU)) :=
  ((CloseTo.bind_right (circUnif S Wb J) fun inst _ => gameV_close U half msgOf encMPK encCT
      (keyOf U P keyW) (authOf U P) (A.runOracle pw) fun x => hR x inst).symm.trans
    (chain_ideal U half msgOf encMPK encCT (keyOf U P keyW) (authOf U P) M w χfl attrOf
      (A.runOracle pw))).trans
    (ideal_close U P pw encMPK encCT setupW keyW simW M w half χs χ χfl attrOf msgOf hS hU A)

/-- **The gap of the masked experiments with a key law of the secret**: if `keyS (mpk, msk) C` is
within `εK` of the public law `keyW mpk C` on the support of the setup and the predicates that do
not authorize the attribute, the gap between the two worlds is at most the statistical loss,
`2 · A.cost · εK` and the gap of the experiment with `keyW` between a real and a uniform
instance. It holds for every adversary. -/
theorem expK_gap_le (A : Program 3) (hS : CloseTo setupW setup0 εS)
    (hU : ∀ mpk, CloseTo (simW mpk) (ctU S Wb J Pos) εU)
    (hflood : ∀ eb ∈ (iidLaw χ (BCol Wb S.τ)).support, ∀ zr : PrI S Pos → Wb → Bool,
      CloseTo ((floodLaw S Pos χfl).map (· + floodShift eb zr)) (floodLaw S Pos χfl) εfl)
    (hR : ∀ x inst, CloseTo (red M w χfl (attrOf x) inst) (V' x inst) εR) {εK : ℝ≥0∞}
    (hK : ∀ x, ∀ v ∈ setupW.support, ∀ C, P.eval C x = false →
      CloseTo (keyS v C) (keyW v.1 C) εK)
    (hfin : statLoss (S := S) (Wb := Wb) (Pos := Pos) (εS + εR) εU εfl ≠ ⊤) (hεK : εK ≠ ⊤) :
    |prob (expK U P pw encMPK encCT M w half χs χ χfl attrOf msgOf (fun σ => keyOf U P keyS σ.2)
          setupW simW true A) (guessOf U) -
        prob (expK U P pw encMPK encCT M w half χs χ χfl attrOf msgOf (fun σ => keyOf U P keyS σ.2)
          setupW simW false A) (guessOf U)| ≤
      (statLoss (S := S) (Wb := Wb) (Pos := Pos) (εS + εR) εU εfl).toReal +
        2 * ((A.cost : ℝ≥0∞) * εK).toReal +
        |prob (onInst U P pw encMPK encCT keyW half msgOf A (circReal S Wb J M χs χ) V')
            (guessOf U) -
          prob (onInst U P pw encMPK encCT keyW half msgOf A (circUnif S Wb J) V') (guessOf U)| := by
  have hr := expM_real_close (U := U) (P := P) (pw := pw) (encMPK := encMPK) (encCT := encCT)
    (keyW := keyW) (simW := simW) (half := half) (χs := χs) (msgOf := msgOf) hS hflood hR A
  have hi := expM_ideal_close (U := U) (P := P) (pw := pw) (encMPK := encMPK) (encCT := encCT)
    (keyW := keyW) (half := half) (χs := χs) (χ := χ) (msgOf := msgOf) hS hU hR A
  have hk : ∀ b, CloseTo
      (expK U P pw encMPK encCT M w half χs χ χfl attrOf msgOf (fun σ => keyOf U P keyS σ.2)
        setupW simW b A)
      (expM U P pw encMPK encCT keyW M w half χs χ χfl attrOf msgOf setupW simW b A)
      (A.cost * εK) := fun b =>
    expM_close_secretKey U P pw encMPK encCT M w half χs χ χfl attrOf msgOf setupW simW b A
      fun x v hv q hq => keyOf_close U P (hK x v hv) q hq
  unfold statLoss at hfin ⊢
  have e1 : εS + (delta1 S Wb Pos + εfl + deltaT S Wb) + εR =
      εS + εR + (delta1 S Wb Pos + εfl + deltaT S Wb) := by ring
  have e2 : εR + (delta5 S Wb Pos + deltaT S Wb) + (εS + εU) =
      delta5 S Wb Pos + deltaT S Wb + (εS + εR + εU) := by ring
  rw [e1] at hr
  rw [e2] at hi
  have h1 : (εS + εR + (delta1 S Wb Pos + εfl + deltaT S Wb)) ≠ ⊤ := fun h => hfin (by simp [h])
  have h2 : (delta5 S Wb Pos + deltaT S Wb + (εS + εR + εU)) ≠ ⊤ := fun h => hfin (by simp [h])
  have hne : (A.cost : ℝ≥0∞) * εK ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hεK
  have br := abs_le.mp (abs_prob_sub_le hr h1 (guessOf U))
  have bi := abs_le.mp (abs_prob_sub_le hi h2 (guessOf U))
  have kt := abs_le.mp (abs_prob_sub_le (hk true) hne (guessOf U))
  have kf := abs_le.mp (abs_prob_sub_le (hk false) hne (guessOf U))
  rw [ENNReal.toReal_add h1 h2]
  have d1 := le_abs_self
    (prob (onInst U P pw encMPK encCT keyW half msgOf A (circReal S Wb J M χs χ) V') (guessOf U) -
      prob (onInst U P pw encMPK encCT keyW half msgOf A (circUnif S Wb J) V') (guessOf U))
  have d2 := neg_abs_le
    (prob (onInst U P pw encMPK encCT keyW half msgOf A (circReal S Wb J M χs χ) V') (guessOf U) -
      prob (onInst U P pw encMPK encCT keyW half msgOf A (circUnif S Wb J) V') (guessOf U))
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [br.1, br.2, bi.1, bi.2, kt.1, kt.2, kf.1, kf.2]

/-- **The advantage against an implementation whose key law reads the secret**: as
`advantage_le`, for the laws `KLaws` with a key law `keyS (mpk, msk) C` within `εK` of a public
law `keyW mpk C` on the support of the setup and the predicates that do not authorize the
attribute. The bound grows by `2 · A.cost · εK`, and the gap of the experiment between a real and
a uniform instance is taken at the public law `keyW`. -/
theorem advantage_le_secretKey {impl : AImpl} {Sim : Program} {encMSK : MSK S Wb J Pos → Bits}
    {E : Ext}
    (hL : KLaws U P impl Sim pw encMPK encMSK encCT setupW keyS
      (encX U M w half χs χ χfl attrOf msgOf) simW)
    (hE : E.advOps = 0) {A : Program 3} (hA : DistAdmissible (ahGame U P impl Sim pw) pw A E)
    (hS : CloseTo setupW setup0 εS) (hU : ∀ mpk, CloseTo (simW mpk) (ctU S Wb J Pos) εU)
    (hflood : ∀ eb ∈ (iidLaw χ (BCol Wb S.τ)).support, ∀ zr : PrI S Pos → Wb → Bool,
      CloseTo ((floodLaw S Pos χfl).map (· + floodShift eb zr)) (floodLaw S Pos χfl) εfl)
    (hR : ∀ x inst, CloseTo (red M w χfl (attrOf x) inst) (V' x inst) εR) {εK : ℝ≥0∞}
    (hK : ∀ x, ∀ v ∈ setupW.support, ∀ C, P.eval C x = false →
      CloseTo (keyS v C) (keyW v.1 C) εK)
    (hfin : statLoss (S := S) (Wb := Wb) (Pos := Pos) (εS + εR) εU εfl ≠ ⊤) (hεK : εK ≠ ⊤) :
    |advantage (ahGame U P impl Sim pw) pw A E| ≤
      (statLoss (S := S) (Wb := Wb) (Pos := Pos) (εS + εR) εU εfl).toReal +
        2 * ((A.cost : ℝ≥0∞) * εK).toReal +
        |prob (onInst U P pw encMPK encCT keyW half msgOf A (circReal S Wb J M χs χ) V')
            (guessOf U) -
          prob (onInst U P pw encMPK encCT keyW half msgOf A (circUnif S Wb J) V') (guessOf U)| := by
  unfold advantage
  rw [guessProb_eq_expK hL hE true hA.1, guessProb_eq_expK hL hE false hA.2]
  exact expK_gap_le A hS hU hflood hR hK hfin hεK

end Chain

end AdvancedCryptography.ExpLUT.MP12
