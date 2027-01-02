import SigabaNeoDSL
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-! # Oracle coupling and game probabilities -/

namespace SigabaNeo.DSL

open Cslib Cslib.Probability
open scoped ENNReal

/-! ### A coupling of two stateful oracles -/

section Couple

variable {Q : Type} {spec : Q → Type} {S S' : Type}

/-- **Coupled oracles**: if on related states every answer of `o'` is the answer of `o` with the
state a function of `o`'s answer and state, related again, the two runs end related; any two
continuations that agree on related states give the same law. -/
theorem runWith_couple (o : (q : Q) → StateT S PMF (spec q)) (o' : (q : Q) → StateT S' PMF (spec q))
    (R : S' → S → Prop)
    (step : ∀ q s' s, R s' s → ∃ upd : spec q × S → S',
      o' q s' = (o q s).map (fun r => (r.1, upd r)) ∧ ∀ r ∈ (o q s).support, R (upd r) r.2)
    {α β : Type} (F : α × S' → PMF β) (G : α × S → PMF β)
    (hFG : ∀ a s' s, R s' s → F (a, s') = G (a, s)) (prog : ProbOracleComp spec α) :
    ∀ s' s, R s' s →
      (ProbOracleComp.runWith o' prog s').bind F = (ProbOracleComp.runWith o prog s).bind G := by
  induction prog using ProbOracleComp.induction with
  | pure a => intro s' s h; simpa using hFG a s' s h
  | sample_bind n cont ih =>
    intro s' s h
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
      PMF.bind_bind]
    exact congrArg (PMF.bind _) (funext fun i => by simpa using ih i s' s h)
  | query_bind q cont ih =>
    intro s' s h
    obtain ⟨upd, he, hR⟩ := step q s' s h
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, he, PMF.bind_map,
      PMF.bind_bind]
    exact PMF.bind_congr_on_support _ _ _ fun r hr => by
      simpa [Function.comp_def] using ih r.1 (upd r) r.2 (hR r hr)

end Couple

/-! ### Event probabilities -/

theorem prob_map {α β : Type} (μ : PMF α) (g : α → β) (f : β → Bool) :
    prob (μ.map g) f = prob μ (f ∘ g) := by
  unfold prob
  rw [PMF.toOuterMeasure_map_apply]
  rfl

theorem prob_le_one {α : Type} (D : PMF α) (f : α → Bool) : prob D f ≤ 1 := by
  unfold prob
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top
    (Cslib.Probability.PMF.toOuterMeasure_le_one D {x | f x})

theorem abs_prob_sub_le {α : Type} {μ ν : PMF α} {ε : ℝ≥0∞} (h : CloseTo μ ν ε) (hε : ε ≠ ⊤)
    (f : α → Bool) : |prob μ f - prob ν f| ≤ ε.toReal := by
  unfold prob
  exact CloseTo.abs_toReal_sub_le ENNReal.toReal_nonneg (by rwa [ENNReal.ofReal_toReal hε]) _

theorem bound_le_pow {ε : ℝ} (hε : 0 < ε) (κ : ℕ) :
    (growth(2 ^ κ)).bound (-ε) κ ≤ (2 : ℝ) ^ κ := by
  norm_num [Size.bound, Size.scale]
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  simpa using mul_le_mul_of_nonneg_right (show 1 + -ε ≤ 1 by linarith)
    (Nat.cast_nonneg (α := ℝ) κ)

/-- Decoding the encoded output tuples of a law. -/
theorem map_decode {α : Type} {n : ℕ} (p : PMF α) (f : α → List Bits)
    (hf : ∀ a, (f a).length = n) :
    (p.map fun a => encodeTuple (f a)).map (decodeTuple n) = p.map f := by
  rw [_root_.PMF.map_comp]
  refine congrArg (fun g => _root_.PMF.map g p) (funext fun a => ?_)
  show decodeTuple n (encodeTuple (f a)) = f a
  rw [← hf a]
  exact decodeTuple_encodeTuple (f a)

/-- Decoding a single output returns the word law lifted to one-element tuples. -/
theorem map_decode_one {α : Type} (p : PMF α) (f : α → Bits) :
    (p.map fun a => encodeTuple [f a]).map (decodeTuple 1) = (p.map f).map (fun w => [w]) :=
  (map_decode (n := 1) p (fun a => [f a]) (fun _ => rfl)).trans
    (_root_.PMF.map_comp f p (fun w => [w])).symm

end SigabaNeo.DSL
