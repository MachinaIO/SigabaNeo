import PE.ExpLUT.Practical.FastTransform.Schedule

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

/-- Successive in-place swaps. Visiting lane 0 has no effect. -/
def swapSweep (d : ℕ) (x : Words) : ℕ → Words
  | 0 => x
  | k+1 =>
    let a := swapSweep d x k
    let j := rev d k
    fun i => if k < j then if i = k then a j else if i = j then a k else a i else a i

theorem swap_prefix (x : Words) (hk : k ≤ 2^d) {i : ℕ} (hi : i < 2^d) :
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

theorem swaps_complete (x : Words) {i : ℕ} (hi : i < 2^d) :
    swapSweep d x (2^d) i = x (rev d i) := by
  rw [swap_prefix x le_rfl hi,pairLeader,ite_eq_left ((min_le_left i (rev d i)).trans_lt hi)]

/-- Ascending spans on a single row. Each stage reads both inputs of a
butterfly from the preceding array before writing either output. -/
def layer (n : ℕ) (r : Words) (k : ℕ) (x : Words) (j : ℕ) : WordC :=
  let off := j % 2^(k+1)
  let i := off % 2^k
  let lo := j - off + i
  let u := x lo
  let v := cmul (x (lo+2^k)) (r (i*(2*n / 2^(k+1))))
  if off < 2^k then plusC u v else IntegerLDL.sub u v

def ascending (n : ℕ) (r x : Words) : ℕ → Words
  | 0 => x
  | k+1 => layer n r k (ascending n r x k)

theorem span_order (r x : Words) {b j : ℕ} (hb : 2^k ∣ b) (hj : j < 2^k) :
    ascending n r x k (b+j) = rawStages n r x k b j := by
  induction k generalizing b j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [ascending,rawStages,this]
  | succ k ih =>
    have hl : 2^k ∣ b := dvd_trans (pow_dvd_pow _ (Nat.le_succ k)) hb
    have hh : 2^k ∣ b+2^k := dvd_add hl dvd_rfl
    have hi := Nat.mod_lt j (show 0 < 2^k by positivity)
    have he : (b+j) % 2^(k+1) = j := by
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hb,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hj]
    rw [ascending,layer,rawStages]
    simp only [he,Nat.add_sub_cancel,ih hl hi,add_right_comm b (j%2^k) (2^k),ih hh hi]

theorem span_input (r x y : Words) (h : ∀ i < 2^k, x i = y i) {j : ℕ} (hj : j < 2^k) :
    ascending n r x k j = rawStages n r y k 0 j := by
  have aux (l b : ℕ) (hb : b+2^l ≤ 2^k) (i : ℕ) :
      rawStages n r x l b i = rawStages n r y l b i := by
    induction l generalizing b i with
    | zero => exact h b (by simp at hb;omega)
    | succ l ih =>
      rw [pow_succ] at hb
      rw [rawStages,rawStages]
      simp only [ih b (by omega),ih (b+2^l) (by omega)]
  simpa using (span_order (n := n) r x (b := 0) (dvd_zero _) hj).trans (aux k 0 (by simp) j)

/-- Integer pre::transform with an explicit swap sweep and ascending spans. -/
def loopTransform (d : ℕ) (inv : Bool) (x : Fin n → WordC) (j : Fin n) :=
  let r := rawRoots n d
  let w := fun i => if inv then IntegerLDL.adj (r i) else r i
  let a := swapSweep (d+1) (swapWord inv r (rawRead x)) (2^(d+1))
  let out := ascending n w a (d+1) j
  if inv then IntegerLDL.divide 64 (cmul out (w j)) (↑n*rawOne) else out

theorem loop_forward (hn : n = 2^(d+1)) (x : Fin n → WordC) :
    loopTransform d false x = rawForward d x := by
  funext j
  have hj : j.val < 2^(d+1) := j.isLt.trans_eq hn
  simp only [loopTransform,Bool.false_eq_true,ite_false,rawForward]
  refine span_input _ _ _ ?_ hj
  exact fun _ hi => swaps_complete _ hi

theorem loop_inverse (hn : n = 2^(d+1)) (x : Fin n → WordC) :
    loopTransform d true x = rawInverse d x := by
  funext j
  have hj : j.val < 2^(d+1) := j.isLt.trans_eq hn
  simp only [loopTransform,ite_true,rawInverse,rawBefore]
  rw [span_input _ (swapSweep (d+1) (swapWord true (rawRoots n d) (rawRead x)) (2^(d+1)))
    (fun i => rawRead x (rev (d+1) i)) (fun _ hi => swaps_complete _ hi) hj]

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
