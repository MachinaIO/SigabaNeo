import PE.ExpLUT.Practical.CircuitUniformKeyMath

/-! Conditional CDT. All bins depend on the runtime signed center.
Only the width and the 70 factors are fixed by the sampling profile. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Moving
open ExpLUTSaved.CDT
open ExpLUTSaved.Uniform.KeyNet ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {S : Type} {G H : Ctx S} {n m k r u v : ℕ} {x : S → ℤ} {i o : S → ℕ}

def vary (A : ExpLUTSaved.CDT.Params) (z : ℤ) := { A with center := z }
def widthK (k : ℕ) := k+10
def bitsK (k : ℕ) := widthK k+3
def tK (k : ℕ) := widthK k+65+129
def Frac (G : Ctx S) (x : S → ℤ) := Word G (fun t => (x t % (U:ℤ)).toNat)
def Frac.up (h : Frac G x) (p : Plan G H u) : Frac H x := Word.up h p

def fractional (w : I n G x) :
    Σ H, Plan G H (0+toMod n 64) ×' Frac H x := by
  obtain ⟨_,p,v⟩ := castI (q := 2^64) le_rfl (iv w) G (Sub.refl _)
  refine ⟨_,p,?_⟩
  simpa only [Frac,Z,U,←ZMod.val_intCast (n := 2^64),Int.toNat_natCast] using v

def baseCost (n : ℕ) := (n+65)*5+diffI (n+65)
def integral (w : I n G x) :
    Σ H, Plan G H (baseCost n) ×' I (n+65) H (fun t => x t / U) := by
  have l : Fits (fun t => (-x t).toNat+(2^64-1)) (n+65) := by
    intro t
    have := w.nbound t; dsimp only at *
    have := Nat.two_pow_pos n
    rw [pow_add]; omega
  obtain ⟨_,p,y⟩ := Net.add w.neg (wc _) l
  obtain ⟨_,s,v⟩ := difference ((w.pos.shr 64).up p) (y.shr 64)
    (fun t => (Nat.div_le_self _ _).trans_lt (w.p.pad (Nat.le_add_right n 65) t))
    (fun t => (Nat.div_le_self _ _).trans_lt (l t))
  refine ⟨_,p.seq s,?_⟩
  convert v using 1
  funext t
  unfold U; norm_num; omega

variable (A : ExpLUTSaved.CDT.Params)
def scaleK (k : ℕ) := subN 65 + 65*3 + (widthK k+65)*5 + (widthK k+65)*(tK k*8)
def massK (k : ℕ) := scaleK k+massCost (tK k)

def massNet (w : Frac G x) (ki : Word G i) (ko : Word G o) (ho : Fits o (widthK k)) :
    Σ H, Plan G H (massK k) ×' Word H
      (fun t => mass (vary A (x t)) (scale (vary A (x t)) (i t) (o t))) := by
  have hp : U < 2^65 := by unfold U; decide
  have g : Fits (fun t => frac (vary A (x t))) 65 :=
    fun t => (frac_le _).trans_lt hp
  obtain ⟨_,a,z⟩ := minusNat (wc U) w (fun _ => hp) g
  obtain ⟨_,p,b⟩ := mux ((ki 0).up a) z (Word.up w a)
    (fun _ => (Nat.sub_le _ _).trans_lt hp) g
  have h : Fits (fun t => 2^64*o t+bias (vary A (x t)) (i t)) (widthK k+65) := by
    intro t
    rw [pow_add]
    have h1 := Nat.mul_le_mul_left (2^64) (ho t)
    have h2 := bias_le (vary A (x t)) (i t)
    unfold U at h2
    dsimp only; omega
  obtain ⟨_,r,d⟩ := Net.add ((ko.shl 64).up (a.seq p)) b h
  have hv : Fits (fun _ : S => inv A) 129 :=
    fun _ => (Nat.div_le_self _ _).trans_lt (by unfold U; decide)
  obtain ⟨_,s,e⟩ := Net.mul d (wc _) h hv
  have ht : Fits (fun t => scale (vary A (x t)) (i t) (o t)) (tK k) :=
    fun t => (Nat.div_le_self _ _).trans_lt (h.mul hv t)
  obtain ⟨_,l,v⟩ := Draw.mass_net A (e.shr 64) ht (by unfold tK; omega)
  exact ⟨_,(((a.seq p).seq r).seq s).seq l,v⟩

def binNet (b : shift A ≤ k) (w : Frac G x) (j : ℤ) (h : 0 ≤ j) (l : j ≤ 193) :
    Σ H, Plan G H (massK k) ×' Word H (fun t => bin (vary A (x t)) j) := by
  by_cases e : j = 2*(half A:ℤ)
  · have z (t : S) : bin (vary A (x t)) j = 0 :=
      ite_eq_left (show j = 2*(half (vary A (x t)):ℤ) from e)
    simp only [z]
    exact ⟨_,Plan.nil.weaken (Nat.zero_le _),wc 0⟩
  let a := j.toNat
  have f : Fits (fun _ : S => off A a 0) (widthK k) :=
    fun _ => (off_lt A _ _ (by unfold a; omega)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right b 10))
  obtain ⟨_,p,v⟩ := massNet A w (wc a) (wc _) f
  refine ⟨_,p,?_⟩
  convert v using 1
  funext t
  let B := vary A (x t)
  change bin B j = mass B (scale B a (off B a 0))
  rw [scale_eq,bin,ite_eq_right (show j ≠ 2*(half B : ℤ) from e)]
  apply congrArg (weight B)
  have m : j/2 * (2:ℤ)^shift B = (off B a 0 : ℤ) := by
    simp only [off,Nat.zero_mod,add_zero,Int.natCast_mul,Int.natCast_pow,Nat.cast_ofNat]
    have : j/2 = (↑(a/2) : ℤ) := by unfold a; omega
    rw [this,mul_comm]
  have s : j%2=0 ↔ a%2=0 := by unfold a; omega
  simp only [coord,s,m]

def totalK (k : ℕ) := 193*(massK k+72*5)
def sumNet (b : shift A ≤ k) (w : Frac G x) (l : Finset ℤ) (h : l ⊆ bins A) :
    Σ H, Plan G H (l.card*(massK k+72*5)) ×' Word H
      (fun t => ∑ j ∈ l, bin (vary A (x t)) j) := by
  induction l using ordered with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,zero_mul]; exact ⟨_,.nil,wc 0⟩
  | @insert j l hj ih =>
    obtain ⟨_,r,u⟩ := ih ((Finset.subset_insert _ _).trans h)
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (h (Finset.mem_insert_self j l))
    obtain ⟨_,s,y⟩ := binNet A b (w.up r) j lo (by have := half_le A; omega)
    have f : Fits (fun t => ∑ i ∈ insert j l, bin (vary A (x t)) i) 72 :=
      fun t => (Finset.sum_le_sum_of_subset h).trans_lt (total_lt (vary A (x t)))
    simp only [Finset.sum_insert hj] at f
    obtain ⟨_,d,z⟩ := Net.add y (u.up s) f
    rw [Finset.card_insert_of_notMem hj,Nat.succ_mul]
    simp only [Finset.sum_insert hj]
    exact ⟨_,r.seq (s.seq d),z⟩

def totalNet (b : shift A ≤ k) (w : Frac G x) (l : Finset ℤ) (h : l ⊆ bins A) :
    Σ H, Plan G H (totalK k) ×' Word H (fun t => ∑ j ∈ l, bin (vary A (x t)) j) := by
  obtain ⟨_,p,v⟩ := sumNet A b w l h
  have a := Finset.card_le_card h
  rw [bins,Int.card_Icc] at a
  have := half_le A
  exact ⟨_,p.weaken (Nat.mul_le_mul_right _ (by omega)),v⟩

def cumulativeNet (b : shift A ≤ k) (w : Frac G x) (j : ℤ) :
    Σ H, Plan G H (totalK k) ×' Word H (fun t => cumulative (vary A (x t)) j) := by
  obtain ⟨_,p,v⟩ := totalNet A b w ((bins A).filter (· < j)) (Finset.filter_subset _ _)
  refine ⟨_,p,?_⟩
  simp only [Finset.sum_filter] at v
  exact v

end
end ExpLUTSaved.Uniform.Moving
