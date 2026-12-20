import PE.Experiment

/-!
# The experiment gives the requirements of `PredicateEncryption`

The proofs of the implementations use the notions of `PE.Experiment`. This module proves that they
give the requirements of the definition `PredicateEncryption` (`PE`):

* `authorized_iff`: the definition's `Authorized` is the experiment's;
* `correctness_of_correct`, `expressiveness_of_expressive`;
* `cost_eq`: the cost of the definition's table is the experiment's `cost` when `q, q_k > 0`;
* `attributeHiding_of_indexed` (in `PE.AgreementHiding`): attribute hiding of the experiment, with
  a separate distinguisher, gives the definition's indistinguishability.
-/

namespace AdvancedEncryption.PE

open SigabaNeo SigabaNeo.DSL

/-! ### Words and outputs -/

theorem length_decodeTuple (n : ℕ) (w : List Bool) : (decodeTuple n w).length = n := by
  unfold decodeTuple
  split
  · rename_i h; exact (Classical.choose_spec h).1
  · exact List.length_replicate

/-- The outputs of an algorithm are as many words as its signature says. -/
theorem length_of_mem_run {Alg : Type} {sig : Alg → AlgSig} (impl : Impl sig) (a : Alg)
    (pw : List Bool) (xs : List (List Bool)) {o : List (List Bool)}
    (ho : o ∈ (impl.run a pw xs).support) : o.length = (sig a).outputs.length := by
  unfold Impl.run at ho
  obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  exact length_decodeTuple _ _

/-- Reading the only output word of a law of one-word outputs. -/
theorem map_getD_apply (μ : PMF (List (List Bool))) (h : ∀ o ∈ μ.support, o.length = 1)
    (w : List Bool) : (μ.map fun o => o.getD 0 []) w = μ [w] := by
  rw [PMF.map_apply, tsum_eq_single [w]]
  · simp
  · intro o ho
    by_cases hs : o ∈ μ.support
    · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp (h o hs)
      have : v ≠ w := fun e => ho (by rw [e])
      simp [this.symm]
    · simp [(PMF.apply_eq_zero_iff μ o).mpr hs]

/-- The experiment's decoding is the definition's. -/
theorem decode_eq {α : Type} (e : α ↪ List Bool) (w : List Bool) :
    PE.decode e w = (@SigabaNeo.DSL.decode α ⟨e⟩ w) := by
  let _ : Encoding α := ⟨e⟩
  unfold PE.decode
  split
  · rename_i h
    exact (Encoding.decode_eq_some.mpr (Classical.choose_spec h)).symm
  · rename_i h
    cases hd : (SigabaNeo.DSL.decode w : Option α) with
    | none => rfl
    | some a => exact absurd ⟨a, Encoding.decode_eq_some.mp hd⟩ h

variable {U : Universe} {p : Params} (impl : Impl sig)

/-! ### Authorization -/

theorem authorized_iff (C : List Bool) (x : U.Attr) :
    (AlgCall.ofImpl (β := Bool) impl .eval (paramsWord U p) [C, encode x]).Returns true ↔
      Authorized p impl C x := by
  unfold AlgCall.Returns Authorized PE.eval
  rw [map_getD_apply _ (fun o ho => (length_of_mem_run impl _ _ _ ho).trans rfl)]
  rfl

end AdvancedEncryption.PE

namespace AdvancedEncryption.PE
open SigabaNeo SigabaNeo.DSL

/-- A law of one-word outputs, read as its word. -/
theorem bind_one {γ : Type} (μ : PMF (List (List Bool))) (h : ∀ o ∈ μ.support, o.length = 1)
    (f : List (List Bool) → PMF γ) (g : List Bool → PMF γ) (hfg : ∀ w, f [w] = g w) :
    μ.bind f = (μ.map fun o => o.getD 0 []).bind g := by
  rw [PMF.bind_map]
  apply PMF.bind_congr_support
  intro o ho
  obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp (h o ho)
  exact hfg w

/-- A law of two-word outputs, read as its pair of words. -/
theorem bind_two {γ : Type} (μ : PMF (List (List Bool))) (h : ∀ o ∈ μ.support, o.length = 2)
    (f : List (List Bool) → PMF γ) (g : List Bool × List Bool → PMF γ)
    (hfg : ∀ a b, f [a, b] = g (a, b)) :
    μ.bind f = (μ.map fun o => (o.getD 0 [], o.getD 1 [])).bind g := by
  rw [PMF.bind_map]
  apply PMF.bind_congr_support
  intro o ho
  match o, h o ho with
  | [a, b], _ => exact hfg a b

variable {U : Universe} {p : Params} (impl : Impl sig)

theorem run_len (a : Alg) (xs : List (List Bool)) :
    ∀ o ∈ (impl.run a (paramsWord U p) xs).support, o.length = (sig a).outputs.length :=
  fun _ ho => length_of_mem_run impl _ _ _ ho

end AdvancedEncryption.PE

namespace AdvancedEncryption.PE
open SigabaNeo SigabaNeo.DSL

theorem bind_one' {γ : Type} (μ : PMF (List (List Bool))) (h : ∀ o ∈ μ.support, o.length = 1)
    (f : List (List Bool) → PMF γ) :
    μ.bind f = (μ.map fun o => o.getD 0 []).bind fun w => f [w] :=
  bind_one μ h f _ fun _ => rfl

theorem bind_two' {γ : Type} (μ : PMF (List (List Bool))) (h : ∀ o ∈ μ.support, o.length = 2)
    (f : List (List Bool) → PMF γ) :
    μ.bind f = (μ.map fun o => (o.getD 0 [], o.getD 1 [])).bind fun ab => f [ab.1, ab.2] :=
  bind_two μ h f _ fun _ _ => rfl

theorem prob_eq_map {β : Type} (ν : PMF β) (E : β → Bool) : prob ν E = ((ν.map E) true).toReal := by
  unfold prob
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

theorem map_ne_true {β : Type} [DecidableEq β] (ν : PMF β) (e : β) :
    ((ν.map fun w => decide (w ≠ e)) true).toReal = 1 - (ν e).toReal := by
  have hf : (ν.map fun w => decide (w ≠ e)) false = ν e := by
    rw [PMF.map_apply, tsum_eq_single e]
    · simp
    · intro w hw; simp [hw]
  have hs := PMF.tsum_coe (ν.map fun w => decide (w ≠ e))
  rw [tsum_bool, hf] at hs
  have h1 : (ν.map fun w => decide (w ≠ e)) true = 1 - ν e := by
    rw [← hs, ENNReal.add_sub_cancel_left (PMF.apply_ne_top _ _)]
  rw [h1, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top, ENNReal.toReal_one]

/-- The correctness game after the inputs and the `require`. -/
noncomputable def corrTail (U : Universe) (p : Params) (impl : Impl sig) (x : U.Attr)
    (C : List Bool) (μ : U.Msg) : Prog Bool :=
  Drawable.prog (AlgCall.ofImpl (β := List Bool × List Bool) impl .setup (paramsWord U p) [])
    fun keys => Drawable.prog (AlgCall.ofImpl (β := List Bool) impl .keyGen (paramsWord U p)
      [encode keys.2, encode C])
    fun sk => Drawable.prog (AlgCall.ofImpl (β := List Bool) impl .enc (paramsWord U p)
      [encode keys.1, encode x, encode μ])
    fun ct => Drawable.prog (AlgCall.ofImpl (β := U.Msg) impl .dec (paramsWord U p)
      [encode sk, encode C, encode ct])
    fun μ' => Prog.winsIf (μ' ≠ μ)

theorem corrTail_wins (U : Universe) (p : Params) (impl : Impl sig) (x : U.Attr)
    (C : List Bool) (μ : U.Msg) :
    prob (Prog.drain (corrTail U p impl x C μ) [] {}) (fun e => Result.wins ⟨[], e.1, e.2⟩) =
      1 - (decryptLaw U p impl x C μ (U.encMsg μ)).toReal := by
  have hl := run_len (U := U) (p := p) impl
  rw [prob_eq_map, ← map_ne_true]
  congr 2
  unfold corrTail decryptLaw PE.setup PE.keyGen PE.enc PE.dec
  simp only [Prog.drain_drawable_call, AlgCall.ofImpl, PMF.map_bind]
  rw [bind_two' _ (hl .setup [])]
  simp only [Cslib.Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
  refine congrArg _ (funext fun ab => ?_)
  simp only [Outs.decodeOuts, Prog.decode_word, Option.bind_some, Option.map_some,
    Prog.drain_drawable_call, Prog.encode_word]
  rw [bind_one' _ (hl .keyGen _), PMF.map_bind]
  refine congrArg _ (funext fun sk => ?_)
  simp only [Prog.drain_drawable_call]
  rw [bind_one' _ (hl .enc _), PMF.map_bind]
  refine congrArg _ (funext fun ct => ?_)
  simp only [Prog.decodeOuts_single, Prog.decode_word, Prog.drain_drawable_call]
  rw [PMF.map_comp, PMF.map_bind, ← PMF.bind_pure_comp]
  apply PMF.bind_congr_support
  intro o ho
  obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp ((hl .dec _ o ho).trans rfl)
  simp only [Function.comp_apply, Prog.decodeOuts_single, List.getD_cons_zero]
  cases hd : (DSL.decode w : Option U.Msg) with
  | none =>
    have hw : w ≠ U.encMsg μ := fun e => by
      rw [e] at hd; exact absurd ((Encoding.decode_encode (α := U.Msg) μ).symm.trans hd) (by simp)
    simp [Result.wins, hw, Prog.drain, PMF.pure_map]
  | some μ' =>
    have hw : U.encMsg μ' = w := Encoding.decode_eq_some.mp hd
    subst hw
    simp only [Result.wins, Prog.drain_winsIf, PMF.pure_map, Bool.false_or]
    congr 1
    by_cases h : μ' = μ
    · subst h; simp
    · simp [h, U.encMsg.injective.ne h]

theorem correctness_of_correct (U : ℕ → Universe) (p : ℕ → Params) (t : Growth)
    (I : ℕ → Impl sig) (h : ∀ n, Correct (U n) (p n) (I n)) :
    (PredicateEncryption U p t).prop .correctness I := by
  intro n
  refine PrWinsLe.of_forall_inputs (fun _ => Prog.closed_require _ (Prog.closed_drawable_call _ fun _ =>
    Prog.closed_drawable_call _ fun _ => Prog.closed_drawable_call _ fun _ => Prog.closed_drawable_call _ fun _ =>
    Prog.closed_winsIf _)) (by positivity) ?_
  rintro ⟨x, C, μ⟩ hadm
  dsimp only at hadm ⊢
  rw [Prog.drain_require] at hadm ⊢
  split_ifs at hadm ⊢ with hA
  swap
  · exfalso
    simpa [Ctx.violate] using hadm _ (PMF.mem_support_pure_iff _ _ |>.mpr rfl)
  have hA' : Authorized (p n) (I n) C x := (authorized_iff (U := U n) (p := p n) (I n) C x).mp hA
  show prob (Prog.drain (corrTail (U n) (p n) (I n) x C μ) [] {}) _ ≤ _
  rw [corrTail_wins]
  have := h n x C hA' μ
  rw [zpow_neg, zpow_natCast]
  linarith

theorem expressiveness_of_expressive (U : ℕ → Universe) (p : ℕ → Params) (t : Growth)
    (I : ℕ → Impl sig) (h : ∀ n, Expressive (U n) (p n) (I n)) :
    (PredicateEncryption U p t).prop .expressiveness I := by
  intro n
  dsimp only
  intro r
  obtain ⟨C, hC⟩ := h n r
  exact ⟨C, fun x => (authorized_iff (U := U n) (p := p n) (I n) C x).trans (hC x)⟩

/-- The cost of the table is the experiment's when every algorithm but `eval` runs. -/
theorem cost_eq (U : ℕ → Universe) (p : ℕ → Params) (t : Growth) (n : ℕ) (impl : Impl sig)
    (hr : 0 < (p n).runs) (hk : 0 < (p n).keyRuns) :
    (PredicateEncryption U p t).cost n impl = cost (p n) impl := by
  have huniv : (Finset.univ : Finset PredicateEncryption.Alg) =
      {.setup, .enc, .keyGen, .dec, .eval} := by
    ext a; cases a <;> simp
  simp only [PredicateEncryption, PrimitiveSpec.toPrimitive, PrimitiveSpec.cost]
  rw [huniv]
  simp [Finset.sum_insert, cost, hr.ne', hk.ne']
  ring

end AdvancedEncryption.PE
