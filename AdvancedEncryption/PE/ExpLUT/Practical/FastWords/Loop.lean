import PE.ExpLUT.Practical.FastWords.Spans

namespace AdvancedEncryption.ExpLUT.Practical.FastWords
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open FastTransform
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

/-- Successive in-place swaps. Visiting lane 0 has no effect. -/
def swapSweep (d : ℕ) (x : RowC) : ℕ → RowC
  | 0 => x
  | k+1 =>
    let a := swapSweep d x k
    let j := rev d k
    fun i => if k < j then if i = k then a j else if i = j then a k else a i else a i

theorem swap_prefix (x : RowC) (hk : k ≤ 2^d) {i : ℕ} (hi : i < 2^d) :
    swapSweep d x k i = if pairLeader d i < k then x (rev d i) else x i := by
  induction k generalizing i with
  | zero => simp [swapSweep]
  | succ k ih =>
    have hk' : k < 2^d := hk
    have hr := rev_lt hk'
    have ht := rev_twice hk'
    rw [swapSweep]
    dsimp only
    by_cases hc : k < rev d k
    · rw [ite_eq_left hc]
      by_cases h : i = k
      · subst i
        rw [ite_eq_left rfl,ih hk'.le hr]
        simp [pairLeader,ht,min_eq_left hc.le,min_eq_right hc.le]
      rw [ite_eq_right h]
      by_cases e : i = rev d k
      · subst i
        rw [ite_eq_left rfl,ih hk'.le hk']
        simp [pairLeader,ht,min_eq_left hc.le,min_eq_right hc.le]
      rw [ite_eq_right e,ih hk'.le hi]
      have hn : k ≠ pairLeader d i := by
        intro he
        have hm := (leader_unique hi hk').mpr he
        exact hm.2.elim (Ne.symm h) (Ne.symm e)
      simp only [show pairLeader d i < k+1 ↔ pairLeader d i < k by omega]
    · rw [ite_eq_right hc,ih hk'.le hi]
      by_cases hn : k = pairLeader d i
      · have hm := (leader_unique hi hk').mpr hn
        have eq : k = rev d k := le_antisymm hm.1 (le_of_not_gt hc)
        have ei : i = k := (hm.2.elim id (eq.trans ·)).symm
        subst i
        simp [← eq]
      simp only [show pairLeader d i < k+1 ↔ pairLeader d i < k by omega]

theorem swaps_complete (x : RowC) {i : ℕ} (hi : i < 2^d) :
    swapSweep d x (2^d) i = x (rev d i) := by
  rw [swap_prefix x le_rfl hi,pairLeader,ite_eq_left ((min_le_left i (rev d i)).trans_lt hi)]

/-- Ascending spans on a single row. Each stage reads both inputs of a
butterfly from the preceding array before writing either output. -/
def layer (r : ℕ → RowC) (k : ℕ) (x : RowC) (j : ℕ) : C :=
  let off := j % 2^(k+1)
  let i := off % 2^k
  let lo := j - off + i
  let u := x lo
  let v := (x (lo+2^k)).times (r k i)
  if off < 2^k then u.plus v else u.minus v

def ascending (r : ℕ → RowC) (x : RowC) : ℕ → RowC
  | 0 => x
  | k+1 => layer r k (ascending r x k)

theorem span_order (r : ℕ → RowC) (x : RowC) {b j : ℕ} (hb : 2^k ∣ b) (hj : j < 2^k) :
    ascending r x k (b+j) = spans r x k b j := by
  induction k generalizing b j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [ascending,spans,this]
  | succ k ih =>
    have hl : 2^k ∣ b := dvd_trans (pow_dvd_pow _ (Nat.le_succ k)) hb
    have hh : 2^k ∣ b+2^k := dvd_add hl dvd_rfl
    have hi := Nat.mod_lt j (show 0 < 2^k by positivity)
    have he : (b+j) % 2^(k+1) = j := by
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hb,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hj]
    rw [ascending,layer,spans]
    simp only [he,Nat.add_sub_cancel,ih hl hi,add_right_comm b (j%2^k) (2^k),ih hh hi]

theorem span_input (r : ℕ → RowC) (x y : RowC) (h : ∀ i < 2^k, x i = y i) {j : ℕ} (hj : j < 2^k) :
    ascending r x k j = spans r y k 0 j := by
  have aux (l b : ℕ) (hb : b+2^l ≤ 2^k) (i : ℕ) :
      spans r x l b i = spans r y l b i := by
    induction l generalizing b i with
    | zero => exact h b (by simp at hb;omega)
    | succ l ih =>
      rw [pow_succ] at hb
      rw [spans,spans]
      simp only [ih b (by omega),ih (b+2^l) (by omega)]
  simpa using (span_order r x (b := 0) (dvd_zero _) hj).trans (aux k 0 (by simp) j)

def sequential (d : ℕ) (inv : Bool) (x : Fin n → C) (j : Fin n) :=
  let z := fun i => if inv then fetch x i else (fetch x i).times (tableC n d i)
  let a := swapSweep (d+1) z (2^(d+1))
  let out := ascending (stageRoots n d inv) a (d+1) j
  if inv then (out.times (tableC n d j).star).over (Q.int n) else out

theorem sequential_forward (hn : n = 2^(d+1)) (x : Fin n → C) :
    sequential d false x = forward d x := by
  funext j
  have hj : j.val < 2^(d+1) := j.isLt.trans_eq hn
  simp only [sequential,Bool.false_eq_true,ite_false,forward]
  refine span_input _ _ _ ?_ hj
  exact fun _ hi => swaps_complete _ hi

theorem sequential_backward (hn : n = 2^(d+1)) (x : Fin n → C) :
    sequential d true x = backward d x := by
  funext j
  have hj : j.val < 2^(d+1) := j.isLt.trans_eq hn
  simp only [sequential,ite_true,backward]
  rw [span_input _ _ (fun i => fetch x (rev (d+1) i)) (fun _ hi => swaps_complete _ hi) hj]

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
