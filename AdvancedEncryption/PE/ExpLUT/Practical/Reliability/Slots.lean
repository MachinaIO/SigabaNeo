import PE.ExpLUT.Practical.Correctness.Verdict

/-! Fair contiguous tape slots and exact rejection probabilities. Each
of the 128 words in a bounded draw is tested with its own 64-bit MSB
encoding. The same reserve can accommodate any smaller rejection threshold. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

abbrev Tape := List Bool
abbrev fair := BitString.uniformList

variable {α : Type}

theorem split (m n : ℕ) (g : Tape → Tape → α) :
    (fair (m+n)).map (fun w => g (w.take m) (w.drop m)) =
      (fair m).bind fun u => (fair n).map (g u) :=
  BitString.uniformList_bind_split m n (fun u v => PMF.pure (g u v))

theorem slot_law {N a n : ℕ} (h : a+n ≤ N) :
    (fair N).map (fun w => slot w a n) = fair n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_assoc]
  have drop : (fair (a+(n+d))).map (fun w => w.drop a) = fair (n+d) := by
    rw [split a (n+d) (fun _ v => v), PMF.bind_const]
    exact PMF.map_id _
  have take : (fair (n+d)).map (fun w => w.take n) = fair n := by
    rw [split n d (fun u _ => u)]
    simp only [show ∀ u : Tape, (fair d).map (fun _ => u) = PMF.pure u from
      fun u => PMF.map_const _ u, PMF.bind_pure]
  exact (PMF.map_comp _ _ (List.take n)).symm.trans
    ((congrArg (fun q : PMF Tape => q.map (List.take n)) drop).trans take)

theorem subslot (w : Tape) (a n i m : ℕ) (h : i+m ≤ n) :
    slot (slot w a n) i m = slot w (a+i) m := by
  unfold slot
  rw [List.drop_take, List.take_take, min_eq_left (by omega : m ≤ n-i), List.drop_drop]

theorem union_bound {Ω : Type} (q : PMF Ω) {n : ℕ} (s : Fin n → Set Ω) (δ : ℝ≥0∞)
    (hc : ∀ i, q.toOuterMeasure (s i) ≤ δ) :
    q.toOuterMeasure {w | ∃ i, w ∈ s i} ≤ n * δ := by
  have e : {w | ∃ i, w ∈ s i} = ⋃ i, s i := Set.ext fun _ => Set.mem_iUnion.symm
  rw [e]
  refine (MeasureTheory.measure_iUnion_fintype_le _ s).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)

def SlotsGood (ok : Tape → Prop) (a n width : ℕ) (w : Tape) :=
  ∀ i : Fin n, ok (slot w (a+i.val*width) width)

/-- The union estimate only needs each single slot to be fair. -/
theorem slots_bound (ok : Tape → Prop) {N a n width : ℕ}
    (layout : a+n*width ≤ N) {δ : ℝ≥0∞}
    (one : (fair width).toOuterMeasure {w | ¬ok w} ≤ δ) :
    (fair N).toOuterMeasure {w | ¬SlotsGood ok a n width w} ≤ n * δ := by
  let s := fun i : Fin n => (fun w => slot w (a+i.val*width) width) ⁻¹' {w | ¬ ok w}
  refine (MeasureTheory.measure_mono (show {w | ¬ SlotsGood ok a n width w} ⊆ {w | ∃ i, w ∈ s i}
    from fun _ h => not_forall.mp h)).trans (union_bound _ s _ ?_)
  intro i
  have hi : a+i.val*width+width ≤ N := by
    rw [Nat.add_assoc, ← Nat.succ_mul]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _).trans layout
  unfold s
  rw [← PMF.toOuterMeasure_map_apply, slot_law hi]
  exact one

def low (limit : ℕ) (w : Tape) : Bool := decide (ofMSB w < limit)

theorem low_mass (limit : ℕ) (h : limit ≤ 2^64) :
    (fair 64).map (low limit) true = (limit : ℝ≥0∞) / (2^64 : ℕ) := by
  have card : (Finset.univ.filter (fun u : Fin (2^64) => u.val < limit)).card = limit := by
    refine Eq.trans ?_ (Finset.card_range limit)
    apply Finset.card_bij (fun u _ => u.val)
    · intro u hu
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
    · exact fun _ _ _ _ e => Fin.ext e
    · intro u hu
      have e := Finset.mem_range.mp hu
      exact ⟨⟨u,e.trans_le h⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,rfl⟩
  unfold fair
  rw [← uniform_map_enc (msbEnc 64) (Fintype.card_fin _), PMF.map_comp, PMF.map_apply,
    tsum_fintype]
  simp only [Function.comp_apply, low, ofMSB_msbEnc, true_eq_decide_iff,
    PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [← Finset.sum_filter, Finset.sum_const, card, nsmul_eq_mul, div_eq_mul_inv]

def allLow (limit : ℕ) : ℕ → Tape → Bool
  | 0, _ => true
  | n+1, w => low limit (w.take 64) && allLow limit n (w.drop 64)

theorem allLow_iff (limit n : ℕ) (w : Tape) :
    allLow limit n w = true ↔ ∀ i < n, ofMSB (slot w (64*i) 64) < limit := by
  induction n generalizing w with
  | zero => simp [allLow]
  | succ n ih =>
    rw [allLow, Bool.and_eq_true, ih, low, decide_eq_true_eq]
    have step (i : ℕ) : slot (w.drop 64) (64*i) 64 = slot w (64*(i+1)) 64 := by
      simp only [slot, List.drop_drop, Nat.mul_succ, Nat.add_comm 64]
    simp_rw [step]
    constructor
    · rintro ⟨a,b⟩ (_|i) hi
      · simpa [slot] using a
      · exact b i (by omega)
    · intro h
      exact ⟨by simpa [slot] using h 0 (by omega), fun i hi => h (i+1) (by omega)⟩

theorem allLow_mass (limit n : ℕ) (h : limit ≤ 2^64) :
    (fair (64*n)).map (allLow limit n) true = ((limit : ℝ≥0∞) / (2^64 : ℕ))^n := by
  induction n with
  | zero =>
    change (fair (64*0)).map (Function.const Tape true) true = _
    rw [PMF.map_const, PMF.pure_apply_self, pow_zero]
  | succ n ih =>
    let step := fun (z : Bool) (v : Tape) => z && allLow limit n v
    rw [Nat.mul_succ, Nat.add_comm (64*n), show allLow limit (n+1) =
      fun w => step (low limit (w.take 64)) (w.drop 64) from rfl,
      split 64 (64*n) (fun u v => step (low limit u) v)]
    change ((fair 64).bind ((fun z => (fair (64*n)).map (step z)) ∘ low limit)) true = _
    rw [← PMF.bind_map, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, low_mass _ h, pow_succ' _ n]
    have z : step false = Function.const Tape false := rfl
    have t : step true = allLow limit n := rfl
    rw [z, t, PMF.map_const, PMF.pure_apply_of_ne _ _ (by decide : true ≠ false),
      mul_zero, add_zero, ih]

def available (limit : ℕ) (w : Tape) := allLow limit 128 w ≠ true

theorem available_mass (limit : ℕ) (h : limit ≤ 2^64) :
    (fair ub).toOuterMeasure {w | ¬available limit w} =
      ((limit : ℝ≥0∞) / (2^64 : ℕ))^128 := by
  have he : {w | ¬available limit w} = (allLow limit 128) ⁻¹' {true} :=
    Set.ext fun _ => not_not
  rw [he, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton]
  exact allLow_mass limit 128 h

theorem bounded_some {w : Tape} {a m limit : ℕ} (hm : 2^64 % m ≤ limit)
    (h : available limit (slot w a ub)) : ∃ z, bounded w a m = some z := by
  cases hv : bounded w a m with
  | some v => exact ⟨_,rfl⟩
  | none =>
    exfalso
    apply h
    rw [allLow_iff]
    intro i hi
    have hz := List.findSome?_eq_none_iff.mp hv i (List.mem_range.mpr hi)
    rw [subslot w a ub (64*i) 64 (by unfold ub; omega)]
    dsimp only at hz
    split at hz
    · exact lt_of_lt_of_le (by assumption) hm
    · cases hz

#print axioms slot_law
#print axioms slots_bound
#print axioms allLow_mass
#print axioms bounded_some
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
