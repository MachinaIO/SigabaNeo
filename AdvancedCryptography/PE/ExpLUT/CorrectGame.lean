import PE.ExpLUT.Game

/-!
# The correctness game of `PredicateEncryption`

`corrGame U P impl pw` is the game `DecryptionError` of the primitive `PredicateEncryption`
(`PredicateEncryption.lean`) at one index, as the DSL elaborates it, for an implementation without oracles
(`correctness_iff`: the requirement `correctness t` is `PrLeInv` of this game, by `Iff.rfl`). The
adversary sends `(x, C, μ)`; the game requires `C x` (`P.eval C x = true`), then runs `setup`,
`keyGen`, `enc`, `dec` and wins when the decrypted message differs from `μ` (or an algorithm's
output does not decode, a fault).

* `drain_corrK`: for an implementation whose algorithms have abstract laws on the words of abstract
  objects (`setup` the words of `v ← ν`, `keyGen` and `enc` on the words of `v` with the laws
  `keyW v` and `encW v`, `dec` a deterministic function `decW v k c`), the rest of the game after an
  authorized input is the experiment `corrLaw`, which ends with `done (decW v k c ≠ μ)`.
* `prLe_corr`: then the game is won with probability at most `ε` against every admissible
  adversary, as soon as `corrLaw` fails with probability at most `ε` on every authorized input.
* `prLeInv_of_pow`: a bound `2^{−κ}` at every index gives `Pr[DecryptionError] ≤ 1 / growth(2^κ)`.
-/

namespace AdvancedCryptography.ExpLUT.Correct

open SigabaNeo.Primitives

open SigabaNeo SigabaNeo.DSL Cslib Cslib.Probability AdvancedCryptography.PE
open scoped ENNReal

variable (U : Universe) (P : FunctionClass U.Attr Bool) (impl : AImpl) (pw : Bits)

/-- The rest of the game `DecryptionError` after the input `(x, C, μ)` is received. -/
noncomputable def corrK (v : U.Attr × P.Desc × U.Msg) : Prog Bool :=
  Prog.require (P.eval v.2.1 v.1 = true)
    (Drawable.prog (Call.ofImpl impl PredicateEncryption.Alg.setup pw [] : Call (Bits × Bits))
      fun kp =>
      Drawable.prog (Call.ofImpl impl PredicateEncryption.Alg.keyGen pw [bits kp.2, bits v.2.1] :
          Call Bits) fun sk =>
        Drawable.prog (Call.ofImpl impl PredicateEncryption.Alg.enc pw
            [bits kp.1, bits v.1, bits v.2.2] : Call Bits) fun ct =>
          Drawable.prog (Call.ofImpl impl PredicateEncryption.Alg.dec pw [bits sk, bits v.2.1, bits ct] :
              Call U.Msg) fun μ' => Prog.ret (μ' ≠ v.2.2))

/-- **The game `DecryptionError`** at one index (`pw` the tuple of the parameters). -/
noncomputable def corrGame : Prog Bool := Prog.recv (corrK U P impl pw)

/-- **The requirement `correctness t`** of `PredicateEncryption` over a family of universes, for
implementations without oracles, is `PrLeInv` of `corrGame`. -/
theorem correctness_iff (Univ : ℕ → Universe) (Pred : ∀ κ, FunctionClass (Univ κ).Attr Bool)
    (t₁ t₂ : Size .bound) (impl : ℕ → AImpl) (I : ℕ → OracleImpl (Oracle.join []).ops) :
    (PredicateEncryption (fun κ => (Univ κ).Attr) (fun κ => (Univ κ).Msg) Pred t₁ t₂ []).prop
        PredicateEncryption.Req.correctness (Oracle.join []) impl I ↔
      PrLeInv (1 + (Oracle.join []).ops + 0)
        (fun κ => corrGame (Univ κ) (Pred κ) (impl κ) (pwOf κ)) pwOf
        (fun κ => Ext.of (Oracle.join []) (I κ)) t₁ := Iff.rfl

theorem corrK_closed (v : U.Attr × P.Desc × U.Msg) : (corrK U P impl pw v).Closed :=
  Prog.closed_require _ (Prog.closed_drawable_call _ fun _ => Prog.closed_drawable_call _
    fun _ => Prog.closed_drawable_call _ fun _ => Prog.closed_drawable_call _ fun _ =>
      Prog.closed_ret _)

/-! ### The rest of the game on abstract laws -/

variable {U P impl pw}
variable {Pk Sk Kt Ct : Type} (ν : PMF (Pk × Sk)) (encMPK : Pk → Bits) (encMSK : Sk → Bits)
  (encSK : Pk × Sk → Kt → Bits) (encCT : Ct → Bits) (keyW : Pk × Sk → PMF Kt)
  (encW : Pk × Sk → PMF Ct) (decW : Pk × Sk → Kt → Ct → U.Msg)

variable [dU : DecidableEq U.Msg]

/-- **The correctness experiment** on abstract laws: `v ← ν`, `k ← keyW v`, `c ← encW v`; `true`
when decryption returns the message. -/
noncomputable def corrLaw (μ : U.Msg) : PMF Bool :=
  ν.bind fun v => (keyW v).bind fun k => (encW v).map fun c => decide (decW v k c = μ)

/-- Without oracles, an algorithm call is the oracle-free call. -/
theorem call_ofImpl_pure {β : Type} [Outs β] (impl : AImpl) (a : PredicateEncryption.Alg) (pw : Bits)
    (xs : List Bits) :
    (Call.ofImpl impl a pw xs : Call β) = .pure (AlgCall.ofImpl impl a pw xs) := rfl

theorem decodeOuts_one (w : Bits) : (Outs.decodeOuts [w] : Option Bits) = some w := by
  simp

/-- **The rest of the game after an authorized input** is the correctness experiment, ending with
`done` of the negated outcome, in the initial context. -/
theorem drain_corrK (E : Ext) (x : U.Attr) (C : P.Desc) (μ : U.Msg) (hC : P.eval C x = true)
    (hs : impl.run PredicateEncryption.Alg.setup pw [] = ν.map fun v => [encMPK v.1, encMSK v.2])
    (hk : ∀ v ∈ ν.support, impl.run PredicateEncryption.Alg.keyGen pw [encMSK v.2, bits C] =
      (keyW v).map fun k => [encSK v k])
    (he : ∀ v ∈ ν.support, impl.run PredicateEncryption.Alg.enc pw [encMPK v.1, bits x, bits μ] =
      (encW v).map fun c => [encCT c])
    (hd : ∀ v ∈ ν.support, ∀ k ∈ (keyW v).support, ∀ c ∈ (encW v).support,
      impl.run PredicateEncryption.Alg.dec pw [encSK v k, bits C, encCT c] =
        PMF.pure [bits (decW v k c)]) :
    Prog.drain (corrK U P impl pw (x, C, μ)) [] { ext := E } =
      (corrLaw ν keyW encW decW μ).map fun b => (Prog.done (!b), ({ ext := E } : Ctx)) := by
  simp only [corrK, hC, Prog.drain_require, ite_true, call_ofImpl_pure,
    Prog.drawable_call_pure, Prog.drain_drawable_call]
  show (impl.run PredicateEncryption.Alg.setup pw []).bind _ = _
  rw [hs, PMF.bind_map, corrLaw, PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun v hv => ?_
  simp only [Function.comp_apply, decodeOuts_pair, Prog.bits_word, Prog.drain_drawable_call]
  show (impl.run PredicateEncryption.Alg.keyGen pw [encMSK v.2, bits C]).bind _ = _
  rw [hk v hv, PMF.bind_map, PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun k hkv => ?_
  simp only [Function.comp_apply, decodeOuts_one, Prog.drain_drawable_call]
  show (impl.run PredicateEncryption.Alg.enc pw [encMPK v.1, bits x, bits μ]).bind _ = _
  rw [he v hv, PMF.bind_map, PMF.map_comp]
  rw [PMF.map]
  refine PMF.bind_congr_on_support _ _ _ fun c hc => ?_
  simp only [Function.comp_apply, decodeOuts_one, Prog.drain_drawable_call]
  show (impl.run PredicateEncryption.Alg.dec pw [encSK v k, bits C, encCT c]).bind _ = _
  rw [hd v hv k hkv c hc, PMF.pure_bind]
  simp only [Prog.decodeOuts_single, HasBits.fromBits_bits, Prog.drain_ret]
  classical
  by_cases h : decW v k c = μ <;> simp [h]

/-- `prob` of a map. -/
theorem prob_map' {α β : Type} (μ : PMF α) (g : α → β) (f : β → Bool) :
    prob (μ.map g) f = prob μ (f ∘ g) := by
  unfold prob
  rw [PMF.toOuterMeasure_map_apply]
  rfl

theorem prob_le_one {α : Type} (D : PMF α) (f : α → Bool) : prob D f ≤ 1 := by
  unfold prob
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top
    (Cslib.Probability.PMF.toOuterMeasure_le_one D {x | f x})

/-- The failure probability of the correctness experiment, as the game counts it. -/
theorem prob_corr_event (E : Ext) (μ : U.Msg) :
    prob ((corrLaw ν keyW encW decW μ).map fun b => (Prog.done (!b), ({ ext := E } : Ctx)))
        (fun e => Result.event ⟨[], e.1, e.2⟩) =
      (corrLaw ν keyW encW decW μ false).toReal := by
  rw [prob_map']
  unfold prob
  congr 1
  rw [PMF.toOuterMeasure_apply]
  rw [tsum_eq_single false]
  · simp [Result.event]
  · intro b hb
    cases b
    · exact absurd rfl hb
    · simp [Result.event]

/-! ### The bound -/

/-- **Correctness at one index from abstract laws.** If for every authorized input the algorithms
have the abstract laws, with a correctness experiment failing with probability at most `ε`, the
game is won with probability at most `ε` against every admissible adversary. The laws may depend
on the input. -/
theorem prLe_corr {ops : ℕ} (E : Ext) (hE : E.advOps = 0) {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (h : ∀ (x : U.Attr) (C : P.Desc) (μ : U.Msg), P.eval C x = true →
      ∃ (Pk Sk Kt Ct : Type) (ν : PMF (Pk × Sk)) (encMPK : Pk → Bits) (encMSK : Sk → Bits)
        (encSK : Pk × Sk → Kt → Bits) (encCT : Ct → Bits) (keyW : Pk × Sk → PMF Kt)
        (encW : Pk × Sk → PMF Ct) (decW : Pk × Sk → Kt → Ct → U.Msg),
        impl.run PredicateEncryption.Alg.setup pw [] = ν.map (fun v => [encMPK v.1, encMSK v.2]) ∧
        (∀ v ∈ ν.support, impl.run PredicateEncryption.Alg.keyGen pw [encMSK v.2, bits C] =
          (keyW v).map fun k => [encSK v k]) ∧
        (∀ v ∈ ν.support, impl.run PredicateEncryption.Alg.enc pw [encMPK v.1, bits x, bits μ] =
          (encW v).map fun c => [encCT c]) ∧
        (∀ v ∈ ν.support, ∀ k ∈ (keyW v).support, ∀ c ∈ (encW v).support,
          impl.run PredicateEncryption.Alg.dec pw [encSK v k, bits C, encCT c] =
            PMF.pure [bits (decW v k c)]) ∧
        corrLaw ν keyW encW decW μ false ≤ ε) (input : Bits) :
    PrLe ops (corrGame U P impl pw) input E ε.toReal := by
  refine PrLe.of_forall_inputs (corrK_closed U P impl pw) hE ENNReal.toReal_nonneg ?_
  rintro ⟨x, C, μ⟩ hadm
  by_cases hC : P.eval C x = true
  · obtain ⟨Pk, Sk, Kt, Ct, ν, encMPK, encMSK, encSK, encCT, keyW, encW, decW, hs, hk, he, hd, hb⟩ :=
      h x C μ hC
    rw [drain_corrK ν encMPK encMSK encSK encCT keyW encW decW E x C μ hC hs hk he hd,
      prob_corr_event]
    exact ENNReal.toReal_mono hε hb
  · exfalso
    have hv := hadm _ (by
      simp only [corrK, hC, Prog.drain_require, ite_false, Bool.false_eq_true]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl)
    simp [Ctx.violate] at hv

/-! ### The asymptotic claim -/

theorem bound_le_pow {ε : ℝ} (hε : 0 < ε) (κ : ℕ) :
    (growth(2 ^ κ)).bound (-ε) κ ≤ (2 : ℝ) ^ κ := by
  norm_num [Size.bound, Size.scale]
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  simpa using mul_le_mul_of_nonneg_right (show 1 + -ε ≤ 1 by linarith)
    (Nat.cast_nonneg (α := ℝ) κ)

/-- **`Pr[G] ≤ 1 / growth(2^κ)`** from a bound `2^{−κ}` at every positive index (at `κ = 0` the
bound `1` always holds). -/
theorem prLeInv_of_pow {ops : ℕ} {g : ℕ → Prog Bool} {input : ℕ → Bits} {E : ℕ → Ext}
    (h : ∀ t, PrLe ops (g (t + 1)) (input (t + 1)) (E (t + 1)) ((2 : ℝ) ^ (t + 1))⁻¹) :
    PrLeInv ops g input E (growth(2 ^ κ)) := by
  refine PrLeInv.of_prLe (δ := fun κ => ((2 : ℝ) ^ κ)⁻¹) (fun κ => ?_) (fun ε hε => ?_)
  · cases κ with
    | zero =>
      intro A _
      simpa [Prog.eventProb] using prob_le_one _ _
    | succ t => exact h t
  · refine Filter.Eventually.of_forall fun κ => ?_
    have hb := bound_le_pow hε κ
    have hpos : 0 < (growth(2 ^ κ)).bound (-ε) κ := Real.rpow_pos_of_pos (by norm_num) _
    rw [one_div]
    exact inv_anti₀ hpos hb

end AdvancedCryptography.ExpLUT.Correct
