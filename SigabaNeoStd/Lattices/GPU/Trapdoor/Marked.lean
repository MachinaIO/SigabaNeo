import SigabaNeoStd.Lattices.GPU.Trapdoor.Fixed
import SigabaNeoStd.Lattices.GPU.Trapdoor.Fields

/-!
# Trial outcomes and extra tape reads

An ambiguous prefix consumes three more words. The flag is generally
correlated with the accepted integer. The joint law below preserves this
correlation when several adaptive draws share a tape.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

set_option exponentiation.threshold 512

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

namespace Geometric

abbrev Head (h : ℕ) := (Fin 16 → Bool) × Bool × Fin h

def pack (h : ℕ) : Head h × ComparisonCoin ≃ Fields h (2^192) where
  toFun x := (x.1.1, x.1.2.1, x.1.2.2, x.2)
  invFun x := ((x.1, x.2.1, x.2.2.1), x.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem highBits_law :
    (PMF.uniformOfFintype ComparisonCoin).map highBits = PMF.uniformOfFintype PrefixBits := by
  let e : ComparisonCoin ≃ PrefixBits × Fin (2^166) :=
    (finProdFinEquiv (m := 2^26) (n := 2^166)).symm
  have he : highBits = Prod.fst ∘ e := rfl
  rw [he, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv, ← PMF.uniformOfFintype_prod,
    PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  have h (x : PrefixBits) : (PMF.uniformOfFintype (Fin (2^166))).map (fun _ ↦ x) =
      PMF.pure x := PMF.map_const _ x
  simp only [h, PMF.bind_pure]

theorem rare {d : FilterData} {b : ℕ} {u : ℝ} (h : ScalarFilter b u d) :
    (PMF.uniformOfFintype ComparisonCoin).toOuterMeasure
      {c | d.test b (highBits c) = none} ≤ 1/2^18 := by
  let t := Finset.univ.filter fun p : PrefixBits ↦ d.test b p = none
  have he : {c | d.test b (highBits c) = none} = highBits ⁻¹' (↑t : Set PrefixBits) := by
    ext
    simp [t]
  rw [he, ← PMF.toOuterMeasure_map_apply, highBits_law, PMF.toOuterMeasure_apply_finset]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul]
  have hc : t.card ≤ 256 := h.sparse
  have hc' : (t.card:ℝ≥0∞) ≤ 256 := by exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_right hc' zero_le).trans ?_
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div]

variable {h : ℕ} {s c : ℝ} (f : Source s c h) (p : Scale s h)

def resolve (a : Argument) (i : ℕ) :=
  Fixed.cutoff (Fixed.quotient (a.numerator % 2^384) a.denominator) i

theorem resolve_eq (p : Scale s h) (z : ℤ) (hb : offset ⌊c⌋ z / h < 16) :
    resolve (f.arg z) (offset ⌊c⌋ z / h) = threshold s c h z := by
  have hu : (f.arg z).quotient < 2^256 :=
    (min_le_left (64 * 2^224) _).trans_lt (by decide)
  rw [resolve, Nat.mod_eq_of_lt (f.numerator_lt p z hb),
    Fixed.quotient_argument _ (f.denom z).1 ((f.denom z).2.trans_lt (by decide)),
    Fixed.cutoff_eq hu hb, f.cutoff]

def flagged (x : Head h) (coin : ComparisonCoin) : Option ℤ × Bool :=
  match bucket x.1 with
  | none => (none, false)
  | some b =>
    let z := candidate ⌊c⌋ h b x.2.1 x.2.2
    let quick := (f.data z).test b.val (highBits coin)
    let exactCut := resolve (f.arg z) b.val
    let accept := quick.getD (decide (coin.val < exactCut))
    (if accept then some z else none, quick.isNone)

def marked [NeZero h] : PMF (Option ℤ × Bool) :=
  (PMF.uniformOfFintype (Head h)).bind fun x ↦
    (PMF.uniformOfFintype ComparisonCoin).map (flagged f x)

theorem candidate_bucket (c : ℝ) [NeZero h] (x : Head h) (b : Fin 16) :
    offset ⌊c⌋ (candidate ⌊c⌋ h b x.2.1 x.2.2) / h = b.val := by
  rw [← ((candidate_eq ⌊c⌋ h b x.2.1 x.2.2 _).mp rfl).2, add_comm, Nat.add_mul_div_right
    _ _ (NeZero.pos h), Nat.div_eq_of_lt x.2.2.isLt, zero_add]

include p in
theorem flagged_exact [NeZero h] (x : Head h) (coin : ComparisonCoin) :
    (flagged f x coin).1 =
      outcome ⌊c⌋ h (2^192) (threshold s c h) (pack h (x,coin)) := by
  unfold flagged outcome
  simp only [pack, Equiv.coe_fn_mk]
  cases he : bucket x.1 with
  | none => rfl
  | some b =>
    let z := candidate ⌊c⌋ h b x.2.1 x.2.2
    have hb : offset ⌊c⌋ z / h = b.val := candidate_bucket c x b
    have hd := f.checked p z (hb.trans_lt b.isLt)
    rw [hb] at hd
    have hcut : resolve (f.arg z) b.val = threshold s c h z := by
      rw [← hb, resolve_eq f p z (hb.trans_lt b.isLt)]
    have ht : ((f.data z).test b.val (highBits coin)).getD
        (decide (coin.val < threshold s c h z)) =
        decide (coin.val < threshold s c h z) := by
      cases e : (f.data z).test b.val (highBits coin) with
      | none => rfl
      | some r =>
        rw [Option.getD_some, hd.exact coin r e, threshold, hb]
    dsimp only [Option.bind]
    simp only [z] at ht hcut
    rw [hcut, ht]
    by_cases hs : coin.val < threshold s c h (candidate ⌊c⌋ h b x.2.1 x.2.2) <;> simp [hs]

include p in
theorem marked_proj [NeZero h] : (marked f).map Prod.fst = proposal s c h := by
  rw [proposal, trial, trialWith, ← PMF.uniformOfFintype_map_equiv (pack h),
    ← PMF.uniformOfFintype_prod, PMF.map_comp, PMF.map_bind, marked, PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext x
  rw [PMF.map_comp, PMF.map_comp]
  exact congrArg (fun g ↦ (PMF.uniformOfFintype ComparisonCoin).map g)
    (funext (flagged_exact f p x))

include p in
theorem marked_sparse [NeZero h] :
    (marked f).toOuterMeasure {z | z.2 = true} ≤ 1/2^18 := by
  rw [marked, PMF.toOuterMeasure_bind_apply]
  calc _ ≤ ∑' x, PMF.uniformOfFintype (Head h) x * (1/2^18) := by
        refine tsum_le_tsum fun x ↦ mul_le_mul_of_nonneg_left ?_ zero_le
        rw [PMF.toOuterMeasure_map_apply]
        cases e : bucket x.1 with
        | none => simp [Set.preimage, flagged, e]
        | some b =>
          let z := candidate ⌊c⌋ h b x.2.1 x.2.2
          have hb : offset ⌊c⌋ z / h = b.val := candidate_bucket c x b
          have hd := f.checked p z (hb.trans_lt b.isLt)
          rw [hb] at hd
          simpa only [Set.preimage, Set.mem_ofPred_eq, flagged, e, Option.isNone_iff_eq_none,
            z] using rare hd
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

abbrev ProposalWords := Word64 × Word64 × Word64 × Word64 × Word64

/-- A full proposal with a reserved second word and three tie words.
Words skipped by the branches do not change the flag or outcome. -/
def wordStep [NeZero h] (w : ProposalWords) : Option ℤ × Bool :=
  let x := (pack h).symm (decode h w)
  flagged f x.1 x.2

def wordLaw [NeZero h] := (PMF.uniformOfFintype ProposalWords).map (wordStep f)

theorem wordLaw_eq [NeZero h] : wordLaw f = marked f := by
  let g : Head h × ComparisonCoin → Option ℤ × Bool := fun x ↦ flagged f x.1 x.2
  have he : wordStep f = g ∘ (pack h).symm ∘ decode h := rfl
  rw [wordLaw, he, ← PMF.map_comp, ← PMF.map_comp, decode_law f.power,
    PMF.uniformOfFintype_map_equiv, ← PMF.uniformOfFintype_prod, PMF.map_bind, marked]
  apply congrArg (PMF.bind _)
  funext x
  rw [PMF.map_comp]
  rfl

end Geometric

end
end SigabaNeo.Lattices.GPU.Trapdoor
