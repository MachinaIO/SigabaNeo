import PE.ExpLUT.Practical.CircuitUniformCompactInstances
/-! The CDT scale is supplied on wires. A single block handles every
reciprocal with the indicated bin layout. The center need not be public. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Calibrated
open ExpLUTSaved.CDT
open ExpLUTSaved.Uniform.KeyNet ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet
open ExpLUTSaved.Uniform.Moving
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m k r u v : ℕ} {x : S → ℤ} {i o : S → ℕ}
  {C : S → CDT.Params}

structure Data (G : Ctx S) (A : CDT.Params) (C : S → CDT.Params) where
  bank : Variable.Bank G (fun t => (C t).factors)
  value : Word G (fun t => inv (C t))
  scale : ∀ t, shift (C t) = shift A
  radius : ∀ t, half (C t) = half A

variable {A : CDT.Params}
def Data.inc (d : Data G A C) (e : G ≼ₛ H) : Data H A C :=
  ⟨d.bank.inc e,fun i => (d.value i).inc e,d.scale,d.radius⟩

theorem Data.steps (d : Data G A C) (t : S) (z : ℤ) : shift (vary (C t) z) = shift A := d.scale t
theorem Data.last (d : Data G A C) (t : S) (z : ℤ) : half (vary (C t) z) = half A := d.radius t
theorem Data.same (d : Data G A C) (t : S) (z : ℤ) : bins (vary (C t) z) = bins A := by
  rw [bins,d.last]; rfl
theorem Data.offset (d : Data G A C) (t : S) (z : ℤ) (i v : ℕ) :
    off (vary (C t) z) i v = off A i v := by rw [off,d.steps]; rfl

variable (A : CDT.Params)
def massNet (bank : Data G A C) (w : Frac G x) (ki : Word G i) (ko : Word G o) (ho : Fits o (widthK k)) :
    Σ H, Plan G H (massK k) ×' Word H
      (fun t => mass (vary (C t) (x t)) (scale (vary (C t) (x t)) (i t) (o t))) := by
  have hp : U < 2^65 := by unfold U; decide
  have g : Fits (fun t => frac (vary (C t) (x t))) 65 :=
    fun t => (frac_le _).trans_lt hp
  obtain ⟨_,a,z⟩ := minusNat (wc U) w (fun _ => hp) g
  obtain ⟨_,p,b⟩ := mux ((ki 0).up a) z (Word.up w a)
    (fun _ => (Nat.sub_le _ _).trans_lt hp) g
  have h : Fits (fun t => 2^64*o t+bias (vary (C t) (x t)) (i t)) (widthK k+65) := by
    intro t
    rw [pow_add]
    have h1 := Nat.mul_le_mul_left (2^64) (ho t)
    have h2 := bias_le (vary (C t) (x t)) (i t)
    unfold U at h2
    dsimp only; omega
  obtain ⟨_,r,d⟩ := Net.add ((ko.shl 64).up (a.seq p)) b h
  have hv : Fits (fun t : S => inv (C t)) 129 :=
    fun _ => (Nat.div_le_self _ _).trans_lt (by unfold U; decide)
  obtain ⟨_,s,e⟩ := Net.mul d (bank.value.up ((a.seq p).seq r)) h hv
  have ht : Fits (fun t => scale (vary (C t) (x t)) (i t) (o t)) (tK k) :=
    fun t => (Nat.div_le_self _ _).trans_lt (h.mul hv t)
  obtain ⟨_,l,v⟩ := Variable.mass_net A (bank.bank.inc ((((a.seq p).seq r).seq s).sub)) (e.shr 64) ht (by unfold tK; omega)
  exact ⟨_,(((a.seq p).seq r).seq s).seq l,v⟩

def binNet (bank : Data G A C) (b : shift A ≤ k) (w : Frac G x) (j : ℤ) (h : 0 ≤ j) (l : j ≤ 193) :
    Σ H, Plan G H (massK k) ×' Word H (fun t => bin (vary (C t) (x t)) j) := by
  by_cases e : j = 2*(half A:ℤ)
  · have z (t : S) : bin (vary (C t) (x t)) j = 0 :=
      ite_eq_left (show j = 2*(half (vary (C t) (x t)):ℤ) from by rw [bank.last]; exact e)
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
  let B := vary (C t) (x t)
  change bin B j = mass B (scale B a (off A a 0))
  have ho : off A a 0 = off B a 0 := (bank.offset t _ _ _).symm
  have hh : half B = half A := bank.last t _
  rw [ho,scale_eq,bin,ite_eq_right (show j ≠ 2*(half B : ℤ) from by rw [hh]; exact e)]
  apply congrArg (weight B)
  have m : j/2 * (2:ℤ)^shift B = (off B a 0 : ℤ) := by
    simp only [off,Nat.zero_mod,add_zero,Int.natCast_mul,Int.natCast_pow,Nat.cast_ofNat]
    have : j/2 = (↑(a/2) : ℤ) := by unfold a; omega
    rw [this,mul_comm]
  have s : j%2=0 ↔ a%2=0 := by unfold a; omega
  simp only [coord,s,m]

def sumNet (bank : Data G A C) (b : shift A ≤ k) (w : Frac G x) (l : Finset ℤ) (h : l ⊆ bins A) :
    Σ H, Plan G H (l.card*(massK k+72*5)) ×' Word H
      (fun t => ∑ j ∈ l, bin (vary (C t) (x t)) j) := by
  induction l using ordered with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,zero_mul]; exact ⟨_,.nil,wc 0⟩
  | @insert j l hj ih =>
    obtain ⟨_,r,u⟩ := ih ((Finset.subset_insert _ _).trans h)
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (h (Finset.mem_insert_self j l))
    obtain ⟨_,s,y⟩ := binNet A (bank.inc r.sub) b (w.up r) j lo (by have := half_le A; omega)
    have f : Fits (fun t => ∑ i ∈ insert j l, bin (vary (C t) (x t)) i) 72 :=
      fun t => (Finset.sum_le_sum_of_subset (show insert j l ⊆ bins (vary (C t) (x t)) by rw [bank.same]; exact h)).trans_lt (total_lt (vary (C t) (x t)))
    simp only [Finset.sum_insert hj] at f
    obtain ⟨_,d,z⟩ := Net.add y (u.up s) f
    rw [Finset.card_insert_of_notMem hj,Nat.succ_mul]
    simp only [Finset.sum_insert hj]
    exact ⟨_,r.seq (s.seq d),z⟩

def totalNet (bank : Data G A C) (b : shift A ≤ k) (w : Frac G x) (l : Finset ℤ) (h : l ⊆ bins A) :
    Σ H, Plan G H (totalK k) ×' Word H (fun t => ∑ j ∈ l, bin (vary (C t) (x t)) j) := by
  obtain ⟨_,p,v⟩ := sumNet A bank b w l h
  have a := Finset.card_le_card h
  rw [bins,Int.card_Icc] at a
  have := half_le A
  exact ⟨_,p.weaken (Nat.mul_le_mul_right _ (by omega)),v⟩

def cumulativeNet (bank : Data G A C) (b : shift A ≤ k) (w : Frac G x) (j : ℤ) :
    Σ H, Plan G H (totalK k) ×' Word H (fun t => cumulative (vary (C t) (x t)) j) := by
  obtain ⟨_,p,v⟩ := totalNet A bank b w ((bins A).filter (· < j)) (Finset.filter_subset _ _)
  refine ⟨_,p,?_⟩
  simp only [Finset.sum_filter] at v
  simp only [cumulative,bank.same]
  exact v

end ExpLUTSaved.Uniform.Calibrated
