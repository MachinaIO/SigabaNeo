import PE.ExpLUT.Practical.CircuitUniformProfileMachines
/-! Evaluate each of the 70 multiplier entries on wires. The same
representation is used for Gaussian noise and conditional GPV draws. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Variable
open ExpLUTSaved.CDT
open ExpLUTSaved.Uniform.KeyNet ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet
open ExpLUTSaved.Uniform.Moving
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m k r u v : ℕ} {x : S → ℤ} {i o : S → ℕ}
  {F : S → BlockSampler.Factors}

def Bank (G : Ctx S) (F : S → BlockSampler.Factors) :=
  ∀ i, Word G (fun t => (F t i).val)

def Bank.inc (w : Bank G F) (h : G ≼ₛ H) : Bank H F := fun i j => (w i j).inc h
def Bank.literal (g : BlockSampler.Factors) : Bank G (fun _ => g) := fun _ => wc _

def withFactors (A : CDT.Params) (f : BlockSampler.Factors) := { A with factors := f }
variable (A : CDT.Params) {f g : S → ℕ}
def factor_net (bank : Bank G F) (kf : Word G f) (w : Word G g) (hg : Fits g 64)
    (is : List (Fin 70)) :
    Σ H, Plan G H (is.length*fCost) ×' Word H (fun t => runFactors (withFactors A (F t)) (f t) is (g t)) := by
  induction is generalizing G g with
  | nil => exact ⟨_,Plan.nil.weaken (by simp),w⟩
  | cons i is ih =>
    have hi : Fits (fun t => (F t i).val) 64 := fun t => (F t i).isLt
    obtain ⟨_,p,v⟩ := Net.mul w (bank i) hg hi
    have hp : Fits (fun t => g t * (F t i).val / 2^64) 64 := by
      intro t
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^64)).mpr
      exact Nat.mul_lt_mul_of_lt_of_lt (hg t) (hi t)
    obtain ⟨_,r,y⟩ := mux ((kf i.val).up p) (v.shr 64) (w.up p) hp hg
    obtain ⟨H,q,z⟩ := ih (bank.inc (p.seq r).sub) (kf.up (p.seq r)) y (fun t => by
      split
      · exact hp t
      · exact hg t)
    exact ⟨_,((p.seq r).seq q).weaken (by rw [List.length_cons,Nat.succ_mul]; unfold fCost; omega),z⟩

def mass_net (bank : Bank G F) (kf : Word G f) (hf : Fits f n) (hn : 68 ≤ n) :
    Σ H, Plan G H (massCost n) ×' Word H (fun t => mass (withFactors A (F t)) (f t)) := by
  obtain ⟨_,p,sq⟩ := Net.mul kf kf hf hf
  obtain ⟨_,r,y⟩ := factor_net A (bank.inc p.sub) ((sq.shr 64).shr 1) (wc (U-1))
    (fun _ => by unfold U; decide) (List.finRange 70)
  have hcut : Fits (fun _ : S => 10*U) 68 := fun _ => by change 10*2^64 < 2^68; decide
  obtain ⟨_,s,d⟩ := less (kf.up (p.seq r)) (wc _) hf (hcut.pad hn)
  obtain ⟨H,q,z⟩ := mux d (y.up s) (wc 0)
    (n := 64) (fun t => factors_lt (withFactors A (F t)) _ _ _ (by unfold U; decide)) (fun _ => by decide)
  refine ⟨_,(((p.seq r).seq s).seq q).weaken (by simp [massCost,prodCost]),?_⟩
  convert z using 1
  funext t
  unfold mass
  split <;> split <;> first | rfl | (rename_i h g; exact (g (decide_eq_true h)).elim) | (rename_i h g; exact (h (of_decide_eq_true g)).elim)

def massNet (bank : Bank G F) (w : Frac G x) (ki : Word G i) (ko : Word G o) (ho : Fits o (widthK k)) :
    Σ H, Plan G H (massK k) ×' Word H
      (fun t => mass (vary (withFactors A (F t)) (x t)) (scale (vary (withFactors A (F t)) (x t)) (i t) (o t))) := by
  have hp : U < 2^65 := by unfold U; decide
  have g : Fits (fun t => frac (vary (withFactors A (F t)) (x t))) 65 :=
    fun t => (frac_le _).trans_lt hp
  obtain ⟨_,a,z⟩ := minusNat (wc U) w (fun _ => hp) g
  obtain ⟨_,p,b⟩ := mux ((ki 0).up a) z (Word.up w a)
    (fun _ => (Nat.sub_le _ _).trans_lt hp) g
  have h : Fits (fun t => 2^64*o t+bias (vary (withFactors A (F t)) (x t)) (i t)) (widthK k+65) := by
    intro t
    rw [pow_add]
    have h1 := Nat.mul_le_mul_left (2^64) (ho t)
    have h2 := bias_le (vary (withFactors A (F t)) (x t)) (i t)
    unfold U at h2
    dsimp only; omega
  obtain ⟨_,r,d⟩ := Net.add ((ko.shl 64).up (a.seq p)) b h
  have hv : Fits (fun _ : S => inv A) 129 :=
    fun _ => (Nat.div_le_self _ _).trans_lt (by unfold U; decide)
  obtain ⟨_,s,e⟩ := Net.mul d (wc _) h hv
  have ht : Fits (fun t => scale (vary (withFactors A (F t)) (x t)) (i t) (o t)) (tK k) :=
    fun t => (Nat.div_le_self _ _).trans_lt (h.mul hv t)
  obtain ⟨_,l,v⟩ := mass_net A (bank.inc ((((a.seq p).seq r).seq s).sub)) (e.shr 64) ht (by unfold tK; omega)
  exact ⟨_,(((a.seq p).seq r).seq s).seq l,v⟩

def binNet (bank : Bank G F) (b : shift A ≤ k) (w : Frac G x) (j : ℤ) (h : 0 ≤ j) (l : j ≤ 193) :
    Σ H, Plan G H (massK k) ×' Word H (fun t => bin (vary (withFactors A (F t)) (x t)) j) := by
  by_cases e : j = 2*(half A:ℤ)
  · have z (t : S) : bin (vary (withFactors A (F t)) (x t)) j = 0 :=
      ite_eq_left (show j = 2*(half (vary (withFactors A (F t)) (x t)):ℤ) from e)
    simp only [z]
    exact ⟨_,Plan.nil.weaken (Nat.zero_le _),wc 0⟩
  let a := j.toNat
  have f : Fits (fun _ : S => off A a 0) (widthK k) :=
    fun _ => (off_lt A _ _ (by unfold a; omega)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right b 10))
  obtain ⟨_,p,v⟩ := massNet A bank w (wc a) (wc _) f
  refine ⟨_,p,?_⟩
  convert v using 1
  funext t
  let B := vary (withFactors A (F t)) (x t)
  change bin B j = mass B (scale B a (off B a 0))
  rw [scale_eq,bin,ite_eq_right (show j ≠ 2*(half B : ℤ) from e)]
  apply congrArg (weight B)
  have m : j/2 * (2:ℤ)^shift B = (off B a 0 : ℤ) := by
    simp only [off,Nat.zero_mod,add_zero,Int.natCast_mul,Int.natCast_pow,Nat.cast_ofNat]
    have : j/2 = (↑(a/2) : ℤ) := by unfold a; omega
    rw [this,mul_comm]
  have s : j%2=0 ↔ a%2=0 := by unfold a; omega
  simp only [coord,s,m]

def sumNet (bank : Bank G F) (b : shift A ≤ k) (w : Frac G x) (l : Finset ℤ) (h : l ⊆ bins A) :
    Σ H, Plan G H (l.card*(massK k+72*5)) ×' Word H
      (fun t => ∑ j ∈ l, bin (vary (withFactors A (F t)) (x t)) j) := by
  induction l using ordered with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,zero_mul]; exact ⟨_,.nil,wc 0⟩
  | @insert j l hj ih =>
    obtain ⟨_,r,u⟩ := ih ((Finset.subset_insert _ _).trans h)
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (h (Finset.mem_insert_self j l))
    obtain ⟨_,s,y⟩ := binNet A (bank.inc r.sub) b (w.up r) j lo (by have := half_le A; omega)
    have f : Fits (fun t => ∑ i ∈ insert j l, bin (vary (withFactors A (F t)) (x t)) i) 72 :=
      fun t => (Finset.sum_le_sum_of_subset h).trans_lt (total_lt (vary (withFactors A (F t)) (x t)))
    simp only [Finset.sum_insert hj] at f
    obtain ⟨_,d,z⟩ := Net.add y (u.up s) f
    rw [Finset.card_insert_of_notMem hj,Nat.succ_mul]
    simp only [Finset.sum_insert hj]
    exact ⟨_,r.seq (s.seq d),z⟩

def totalNet (bank : Bank G F) (b : shift A ≤ k) (w : Frac G x) (l : Finset ℤ) (h : l ⊆ bins A) :
    Σ H, Plan G H (totalK k) ×' Word H (fun t => ∑ j ∈ l, bin (vary (withFactors A (F t)) (x t)) j) := by
  obtain ⟨_,p,v⟩ := sumNet A bank b w l h
  have a := Finset.card_le_card h
  rw [bins,Int.card_Icc] at a
  have := half_le A
  exact ⟨_,p.weaken (Nat.mul_le_mul_right _ (by omega)),v⟩

def cumulativeNet (bank : Bank G F) (b : shift A ≤ k) (w : Frac G x) (j : ℤ) :
    Σ H, Plan G H (totalK k) ×' Word H (fun t => cumulative (vary (withFactors A (F t)) (x t)) j) := by
  obtain ⟨_,p,v⟩ := totalNet A bank b w ((bins A).filter (· < j)) (Finset.filter_subset _ _)
  refine ⟨_,p,?_⟩
  simp only [Finset.sum_filter] at v
  exact v

end ExpLUTSaved.Uniform.Variable
