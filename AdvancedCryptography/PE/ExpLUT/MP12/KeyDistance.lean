import PE.ExpLUT.GameHybrid
import PE.Utils.Game.KeyDistance

/-!
# A statistical change of the key law in the games of ExpLUT

The experiments of `PE.ExpLUT.GameHybrid` with one key law replaced by another, through
`PE.Utils.Game.KeyDistance`. The two laws need to be within `εK` only for a public key in the
support of the experiment's setup and a predicate that does not authorize the selected attribute;
the experiments are then within `A.cost · εK` (a program makes at most `cost` key queries,
`Generic.keyBounded_runOracle`).

* `gameV_close_key`, `gameV_close_keyOf`, `onInst_close_key`: the experiment `gameV` of the chain,
  for the views `(mpk, ct₀)` in the support of `V x`;
* `expM_close_key`: the masked lazy experiment `expM`, for the keys in the support of the setup;
* `expM_close_secretKey`: the same from a key law that reads the whole secret `(x, mpk, msk)`, as
  the law of a sampler run with the trapdoor;
* `expM_close_common`: two secret-dependent key laws within `ε₀` and `ε₁` of a common public law.
-/

set_option linter.unusedSectionVars false

namespace AdvancedCryptography.ExpLUT.MP12

open SigabaNeo SigabaNeo.DSL SigabaNeo.Lattices Cslib Cslib.Probability AdvancedCryptography.PE
open scoped ENNReal

variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R] {S : Setting R} {Wb J Pos : Type}
  [Fintype Wb] [DecidableEq Wb] [Nonempty Wb] [Fintype J] [DecidableEq J] [Fintype Pos]
  [DecidableEq Pos]

/-! ### The experiment of the chain -/

section GameV

variable (U : Universe) (half : R) (msgOf : U.Msg → R)
  (encMPK : MPK S Wb J Pos → List Bool) (encCT : Ciphertext S Wb J Pos → List Bool)
  (authB : List Bool → U.Attr → Bool)

/-- **The key answers of `gameV` within `εK`** on the views in the support and the unauthorized
queries: the experiments are within `n εK` for `n` key queries. -/
theorem gameV_close_key {α : Type}
    {prog : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α} {n : ℕ}
    (hq : Generic.KeyBounded prog n) {KGi KGi' : MPK S Wb J Pos → List Bool → PMF (List Bool)}
    (V : U.Attr → PMF (MPK S Wb J Pos × Ciphertext S Wb J Pos)) {εK : ℝ≥0∞}
    (hK : ∀ x, ∀ p ∈ (V x).support, ∀ w, authB w x = false →
      CloseTo (KGi p.1 w) (KGi' p.1 w) εK) :
    CloseTo (gameV U half msgOf encMPK encCT KGi authB prog V)
      (gameV U half msgOf encMPK encCT KGi' authB prog V) (n * εK) := by
  unfold gameV
  refine (Generic.closeTo_runWith_key (specV U half msgOf encMPK encCT KGi authB V)
    (specV U half msgOf encMPK encCT KGi' authB V) rfl rfl rfl rfl (fun x σ hσ C => ?_) hq).map _
  simp only [specV, PMF.support_map, Set.mem_image] at hσ
  obtain ⟨p, hp, rfl⟩ := hσ
  simp only [specV]
  cases hC : authB C x
  · simpa using hK x p hp C hC
  · simpa using (CloseTo.refl (PMF.pure ([] : List Bool))).mono (bot_le (a := εK))

variable (P : FunctionClass U.Attr Bool)

/-- Key laws within `εK` on the predicates that do not authorize `x` give answers within `εK` to
the query words that are not authorized for `x`. The two laws may read different objects (a public
key, a secret, the coins of a reduction). -/
theorem keyOf_close {Pk Pk' : Type} {keyW : Pk → P.Desc → PMF Bits}
    {keyW' : Pk' → P.Desc → PMF Bits} {mpk : Pk} {mpk' : Pk'} {x : U.Attr}
    {εK : ℝ≥0∞} (h : ∀ C, P.eval C x = false → CloseTo (keyW mpk C) (keyW' mpk' C) εK) (w : Bits)
    (hw : authOf U P w x = false) : CloseTo (keyOf U P keyW mpk w) (keyOf U P keyW' mpk' w) εK := by
  unfold keyOf
  unfold authOf at hw
  split
  · rename_i C hC
    rw [hC] at hw
    exact h C hw
  · exact (CloseTo.refl _).mono bot_le

variable (pw : Bits)

/-- **The key law of `gameV` replaced**, against a circuit program: within `A.cost · εK`. -/
theorem gameV_close_keyOf (A : Program 3) {keyW keyW' : MPK S Wb J Pos → P.Desc → PMF Bits}
    (V : U.Attr → PMF (MPK S Wb J Pos × Ciphertext S Wb J Pos)) {εK : ℝ≥0∞}
    (hK : ∀ x, ∀ p ∈ (V x).support, ∀ C, P.eval C x = false →
      CloseTo (keyW p.1 C) (keyW' p.1 C) εK) :
    CloseTo (gameV U half msgOf encMPK encCT (keyOf U P keyW) (authOf U P) (A.runOracle pw) V)
      (gameV U half msgOf encMPK encCT (keyOf U P keyW') (authOf U P) (A.runOracle pw) V)
      (A.cost * εK) :=
  gameV_close_key U half msgOf encMPK encCT (authOf U P) (Generic.keyBounded_runOracle A pw) V
    fun x p hp w hw => keyOf_close U P (hK x p hp) w hw

/-- **The key law of the experiment on an instance replaced**: within `A.cost · εK`, when the two
laws are within `εK` on the views of every instance. -/
theorem onInst_close_key (A : Program 3) {keyW keyW' : MPK S Wb J Pos → P.Desc → PMF Bits}
    (D : PMF (CircInst S Wb J))
    (V' : U.Attr → CircInst S Wb J → PMF (MPK S Wb J Pos × Ciphertext S Wb J Pos)) {εK : ℝ≥0∞}
    (hK : ∀ x inst, ∀ p ∈ (V' x inst).support, ∀ C, P.eval C x = false →
      CloseTo (keyW p.1 C) (keyW' p.1 C) εK) :
    CloseTo (onInst U P pw encMPK encCT keyW half msgOf A D V')
      (onInst U P pw encMPK encCT keyW' half msgOf A D V') (A.cost * εK) :=
  CloseTo.bind_right _ fun inst _ =>
    gameV_close_keyOf U half msgOf encMPK encCT P pw A (fun x => V' x inst)
      fun x p hp => hK x inst p hp

end GameV

/-! ### The masked lazy experiment -/

section Lazy

variable (U : Universe) (P : FunctionClass U.Attr Bool) (pw : Bits)
  (encMPK : MPK S Wb J Pos → Bits) (encCT : Ciphertext S Wb J Pos → Bits)
  (M : HelperMap S J) (w : ℕ) (half : R) (χs χ χfl : PMF R) (attrOf : U.Attr → Pos → ℕ)
  (msgOf : U.Msg → R)

/-- The lazy challenger whose key answers read the whole secret `(x, mpk, msk)`, with every
authorized key query answered by the empty word. -/
noncomputable abbrev lazyK (keyS : U.Attr × MPK S Wb J Pos × MSK S Wb J Pos → Bits → PMF Bits)
    (sv : PMF (MPK S Wb J Pos × MSK S Wb J Pos))
    (sw : MPK S Wb J Pos → PMF (Ciphertext S Wb J Pos)) (isReal : Bool) :
    Generic.Spec U (U.Attr × MPK S Wb J Pos × MSK S Wb J Pos) :=
  ({ lazySpec U P encMPK encCT sv (fun _ _ => PMF.pure [])
      (encX U M w half χs χ χfl attrOf msgOf) sw isReal with key := keyS }).mask Prod.fst

/-- The observable law of the masked lazy experiment with the secret-dependent key law `keyS`. -/
noncomputable abbrev expK (keyS : U.Attr × MPK S Wb J Pos × MSK S Wb J Pos → Bits → PMF Bits)
    (sv : PMF (MPK S Wb J Pos × MSK S Wb J Pos))
    (sw : MPK S Wb J Pos → PMF (Ciphertext S Wb J Pos)) (isReal : Bool) (A : Program 3) :=
  (ProbOracleComp.runWith (Generic.oracle (lazyK U P encMPK encCT M w half χs χ χfl attrOf msgOf
    keyS sv sw isReal)) (A.runOracle pw) {}).map Generic.obs

/-- A key law of the public key is a key law of the secret. -/
theorem expK_keyOf (keyW : MPK S Wb J Pos → P.Desc → PMF Bits)
    (sv : PMF (MPK S Wb J Pos × MSK S Wb J Pos))
    (sw : MPK S Wb J Pos → PMF (Ciphertext S Wb J Pos)) (isReal : Bool) (A : Program 3) :
    expK U P pw encMPK encCT M w half χs χ χfl attrOf msgOf (fun σ => keyOf U P keyW σ.2.1) sv sw
        isReal A =
      expM U P pw encMPK encCT keyW M w half χs χ χfl attrOf msgOf sv sw isReal A := rfl

/-- **Two secret-dependent key laws within `εK`** on the keys in the support of the setup and the
query words that are not authorized: the masked lazy experiments are within `A.cost · εK`. -/
theorem expK_close {keyS keyS' : U.Attr × MPK S Wb J Pos × MSK S Wb J Pos → Bits → PMF Bits}
    (sv : PMF (MPK S Wb J Pos × MSK S Wb J Pos))
    (sw : MPK S Wb J Pos → PMF (Ciphertext S Wb J Pos)) (isReal : Bool) (A : Program 3)
    {εK : ℝ≥0∞}
    (hK : ∀ x, ∀ v ∈ sv.support, ∀ q, authOf U P q x = false →
      CloseTo (keyS (x, v) q) (keyS' (x, v) q) εK) :
    CloseTo (expK U P pw encMPK encCT M w half χs χ χfl attrOf msgOf keyS sv sw isReal A)
      (expK U P pw encMPK encCT M w half χs χ χfl attrOf msgOf keyS' sv sw isReal A)
      (A.cost * εK) := by
  refine (Generic.closeTo_runWith_key_mask
    { lazySpec U P encMPK encCT sv (fun _ _ => PMF.pure [])
        (encX U M w half χs χ χfl attrOf msgOf) sw isReal with key := keyS }
    { lazySpec U P encMPK encCT sv (fun _ _ => PMF.pure [])
        (encX U M w half χs χ χfl attrOf msgOf) sw isReal with key := keyS' }
    rfl rfl rfl rfl Prod.fst (fun x σ hσ => ?_)
    (fun x σ hσ C hC => ?_) (Generic.keyBounded_runOracle A pw)).map Generic.obs
  · simp only [lazySpec, PMF.support_map, Set.mem_image] at hσ
    obtain ⟨v, -, rfl⟩ := hσ; rfl
  · simp only [lazySpec, PMF.support_map, Set.mem_image] at hσ
    obtain ⟨v, hv, rfl⟩ := hσ
    exact hK x v hv C hC

/-- **The key law of the masked lazy experiment replaced**: within `A.cost · εK`, when the two
laws are within `εK` on the public keys in the support of the setup and the predicates that do
not authorize the attribute. -/
theorem expM_close_key {keyW keyW' : MPK S Wb J Pos → P.Desc → PMF Bits}
    (sv : PMF (MPK S Wb J Pos × MSK S Wb J Pos))
    (sw : MPK S Wb J Pos → PMF (Ciphertext S Wb J Pos)) (isReal : Bool) (A : Program 3)
    {εK : ℝ≥0∞}
    (hK : ∀ x, ∀ v ∈ sv.support, ∀ C, P.eval C x = false →
      CloseTo (keyW v.1 C) (keyW' v.1 C) εK) :
    CloseTo (expM U P pw encMPK encCT keyW M w half χs χ χfl attrOf msgOf sv sw isReal A)
      (expM U P pw encMPK encCT keyW' M w half χs χ χfl attrOf msgOf sv sw isReal A)
      (A.cost * εK) :=
  expK_close U P pw encMPK encCT M w half χs χ χfl attrOf msgOf sv sw isReal A
    fun x v hv q hq => keyOf_close U P (hK x v hv) q hq

/-- **A sampler run with the trapdoor, replaced by a public key law**: if the key law `keyS` of the
secret `(x, mpk, msk)` is within `εK` of the law `keyW mpk` on the support of the setup and the
predicates that do not authorize `x`, the masked lazy experiment with `keyS` is within
`A.cost · εK` of the experiment `expM` with `keyW`. -/
theorem expM_close_secretKey
    {keyS : U.Attr × MPK S Wb J Pos × MSK S Wb J Pos → Bits → PMF Bits}
    {keyW : MPK S Wb J Pos → P.Desc → PMF Bits}
    (sv : PMF (MPK S Wb J Pos × MSK S Wb J Pos))
    (sw : MPK S Wb J Pos → PMF (Ciphertext S Wb J Pos)) (isReal : Bool) (A : Program 3)
    {εK : ℝ≥0∞}
    (hK : ∀ x, ∀ v ∈ sv.support, ∀ q, authOf U P q x = false →
      CloseTo (keyS (x, v) q) (keyOf U P keyW v.1 q) εK) :
    CloseTo (expK U P pw encMPK encCT M w half χs χ χfl attrOf msgOf keyS sv sw isReal A)
      (expM U P pw encMPK encCT keyW M w half χs χ χfl attrOf msgOf sv sw isReal A)
      (A.cost * εK) :=
  expK_close U P pw encMPK encCT M w half χs χ χfl attrOf msgOf sv sw isReal A hK

/-- **Two samplers close to a common public key law**: the masked lazy experiments with two
secret-dependent key laws within `ε₀` and `ε₁` of `keyW mpk` are within
`A.cost · ε₀ + A.cost · ε₁`. -/
theorem expM_close_common
    {keyS₀ keyS₁ : U.Attr × MPK S Wb J Pos × MSK S Wb J Pos → Bits → PMF Bits}
    {keyW : MPK S Wb J Pos → P.Desc → PMF Bits}
    (sv : PMF (MPK S Wb J Pos × MSK S Wb J Pos))
    (sw : MPK S Wb J Pos → PMF (Ciphertext S Wb J Pos)) (isReal : Bool) (A : Program 3)
    {ε₀ ε₁ : ℝ≥0∞}
    (hK₀ : ∀ x, ∀ v ∈ sv.support, ∀ q, authOf U P q x = false →
      CloseTo (keyS₀ (x, v) q) (keyOf U P keyW v.1 q) ε₀)
    (hK₁ : ∀ x, ∀ v ∈ sv.support, ∀ q, authOf U P q x = false →
      CloseTo (keyS₁ (x, v) q) (keyOf U P keyW v.1 q) ε₁) :
    CloseTo (expK U P pw encMPK encCT M w half χs χ χfl attrOf msgOf keyS₀ sv sw isReal A)
      (expK U P pw encMPK encCT M w half χs χ χfl attrOf msgOf keyS₁ sv sw isReal A)
      (A.cost * ε₀ + A.cost * ε₁) :=
  (expM_close_secretKey U P pw encMPK encCT M w half χs χ χfl attrOf msgOf sv sw isReal A hK₀).trans
    (expM_close_secretKey U P pw encMPK encCT M w half χs χ χfl attrOf msgOf sv sw isReal A
      hK₁).symm

end Lazy

end AdvancedCryptography.ExpLUT.MP12
