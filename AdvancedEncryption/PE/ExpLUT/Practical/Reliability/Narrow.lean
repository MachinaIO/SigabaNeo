import PE.ExpLUT.Practical.Reliability.Slots

/-! A zero-shift table accepts the first triple. The logical rank is exactly
the first MSB word, with no assumption on the later two words. This covers
the trapdoor and fresh encryption tables, including the zero-width branch. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

open BlockSampler.IntegerTable

def headCoins (w : Tape) : CDT.Block.Coins 64 :=
  Function.invFun FiniteSampler.triple.enc (w.take 192)

abbrev rankOK (lost : ℕ) (w : Tape) := (headCoins w).1.val < 2^64 - lost

theorem head_value (w : Tape) (h : w.length = db) :
    (headCoins w).1.val = ofMSB (slot w 0 64) := by
  have hw : (w.take 192).length = 192 := by rw [List.length_take,h]; decide
  rw [headCoins, Extension.words_inv _ hw]
  change ofMSB ((w.take 192).take 64) % (2^64) = _
  rw [List.take_take, min_eq_left (by decide : 64 ≤ 192)]
  simp only [slot, List.drop_zero]
  exact Nat.mod_eq_of_lt ((ofMSB_lt _).trans_le
    (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _)))

theorem rank_law (lost : ℕ) (h : lost ≤ 2^64) :
    (fair db).toOuterMeasure {w | ¬rankOK lost w} = (lost : ℝ≥0∞) / (2^64 : ℕ) := by
  let flag := fun w : Tape => decide (rankOK lost w)
  have hm : (fair db).map flag = (fair 64).map (low (2^64-lost)) := by
    have eq := slot_law (N := db) (a := 0) (n := 64) (by decide)
    rw [← eq, PMF.map_comp]
    apply PMF.map_congr_on_support
    intro w hw
    simp only [flag, rankOK, head_value w (BitString.length_of_mem_support_uniformList hw),
      Function.comp_apply, low]
  have e : {w | ¬rankOK lost w} = flag ⁻¹' {false} := by
    ext w
    simp [flag]
  rw [e, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton, hm]
  let μ := (fair 64).map (low (2^64-lost))
  apply (ENNReal.add_right_inj (μ.apply_ne_top true)).mp
  have ht := μ.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at ht
  rw [ht]
  unfold μ
  rw [low_mass _ (Nat.sub_le _ _), ← ENNReal.add_div, ← Nat.cast_add, Nat.sub_add_cancel h]
  exact (ENNReal.div_self (by norm_num) (ENNReal.natCast_ne_top _)).symm

theorem first (t : Table) (hs : t.bins.shift = 0) (r : ℕ) (w : Tape) :
    (FiniteSampler.retries t (r+1)).read w =
      some (CDT.Block.point t.bins (t.bins.weights.findBin 64 (headCoins w).1) 0) := by
  rw [FiniteSampler.retries]
  dsimp only [FiniteSampler.Draw.thenRead, FiniteSampler.one, Function.comp_apply]
  simp only [CDT.Block.attempt, hs, pow_zero, Nat.mod_one, true_or, ite_true,
    CDT.Block.point, headCoins]

theorem sample_first (t : Table) (hs : t.bins.shift = 0) (w : Tape) :
    FiniteSampler.sample t w =
      some (CDT.Block.point t.bins (t.bins.weights.findBin 64 (headCoins w).1) 0) :=
  first t hs 127 w

theorem gather_some {α ι : Type} [Fintype ι] (g : ι → Option α)
    (h : ∀ i, ∃ x, g i = some x) : ∃ z, gather g = some z := by
  have h' : ∀ i, (g i).isSome := fun i => Option.isSome_iff_exists.mpr (h i)
  rw [gather, dite_eq_left h']
  exact ⟨_,rfl⟩

def normal (s : ℚ) : Parameters := ⟨0, ⌊s * IntegerTable.unit⌋₊, factors⟩

theorem trap_shape : Valid (normal trapdoorStdDev) ∧ shift (normal trapdoorStdDev) = 0 := by
  have lo : IntegerTable.unit ≤ (normal trapdoorStdDev).sigma := by
    apply Nat.le_floor
    norm_num [IntegerTable.unit, trapdoorStdDev]
  have hi : (normal trapdoorStdDev).sigma < 8 * IntegerTable.unit := by
    apply Nat.floor_lt (by norm_num [IntegerTable.unit,trapdoorStdDev]) |>.mpr
    norm_num [IntegerTable.unit, trapdoorStdDev]
  exact ⟨validTable _ rfl lo, ite_eq_left ((Nat.div_lt_iff_lt_mul (by decide)).mpr hi)⟩

theorem trap_some (n q : ℕ) (w : Tape) (a : ℕ) :
    ∃ z, noisePoly factors n q trapdoorStdDev none w a = some z := by
  unfold noisePoly
  split
  · exact ⟨_,rfl⟩
  apply gather_some
  intro i
  change ∃ z, ((gaussian (normal trapdoorStdDev) w (a+i.val*db)).bind
    fun y => some (y : ZMod q)) = some z
  rw [gaussian, dite_eq_left trap_shape.1, sample_first _ trap_shape.2]
  exact ⟨_,rfl⟩

#print axioms rank_law
#print axioms sample_first
#print axioms trap_some
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
