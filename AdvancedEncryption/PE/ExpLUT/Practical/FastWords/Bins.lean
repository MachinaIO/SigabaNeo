import PE.ExpLUT.Practical.FastWords.TableMass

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

open BlockSampler BlockSampler.IntegerTable
open scoped Classical

def grow (w : ℕ) : ℕ → ℕ → ℕ
  | 0,u => u
  | k+1,u => if u ≤ w/2 then grow w k (u*2) else u

theorem grow_eq {w i : ℕ} (hp : 0 < w) (hl : i ≤ w.log2) (hu : w.log2 < i+k) :
    grow w k (2^i) = 2^w.log2 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have eq : 2^i ≤ w/2 ↔ i+1 ≤ w.log2 := by
      rw [Nat.le_div_iff_mul_le (by decide),← pow_succ,Nat.le_log2 hp.ne']
    rw [grow]
    split
    · rename_i h
      rw [← pow_succ]
      exact ih (eq.mp h) (by omega)
    · rename_i h
      exact congrArg (fun k => 2^k) (show i = w.log2 by omega)

def stepSize (s : Q) :=
  if s.mag.hi.val < 8 then 1 else grow s.mag.hi.val 54 1

def binCount (s : Q) :=
  if stepSize s = 1 then 24*(s.mag.hi.val+1) else 48

variable {x s : Q} {A : Parameters}

theorem SafeTable.shape (h : SafeTable x s A) :
    stepSize s = 2^IntegerTable.shift A ∧ binCount s = 2*IntegerTable.half A ∧
    binCount s ≤ 192 ∧ IntegerTable.half A * stepSize s < 2^60 := by
  have hh := h.guards_ok.2.2.2
  have e : A.sigma / unit = s.mag.hi.val := h.width.high.symm
  unfold binCount stepSize IntegerTable.shift IntegerTable.half
  rw [e]
  by_cases h₀ : s.mag.hi.val < 8
  · simp only [h₀,ite_true,pow_zero]
    norm_num
    omega
  have he := grow_eq (i := 0) (k := 54) hh.1 (Nat.zero_le _)
    (by rw [zero_add,Nat.log2_lt hh.1.ne'];exact hh.2)
  have hs : 2^s.mag.hi.val.log2 ≤ s.mag.hi.val := Nat.log2_self_le hh.1.ne'
  have hn : 2^s.mag.hi.val.log2 ≠ 1 := by
    have hu : 3 ≤ s.mag.hi.val.log2 := (Nat.le_log2 hh.1.ne').mpr (by omega)
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2) hu
    omega
  rw [pow_zero] at he
  simp only [ite_eq_right h₀]
  rw [he,ite_eq_right hn]
  omega

def offsetOf (s : Q) (k : ℕ) := k/2 * stepSize s
def sideOf (k : ℕ) : Bool := decide (k%2 ≠ 0)

theorem SafeTable.offset_bound (h : SafeTable x s A) (hk : k < binCount s)
    {i : ℕ} (hi : i < stepSize s) : offsetOf s k + i < 2^60 := by
  obtain ⟨_,e,_,hu⟩ := h.shape
  have hb : k/2 + 1 ≤ IntegerTable.half A := by omega
  have hm := Nat.mul_le_mul_right (stepSize s) hb
  rw [Nat.add_mul,one_mul] at hm
  unfold offsetOf
  omega

def envelope (x s : Q) (f : Factors) (k : ℕ) :=
  mass (distance x s (sideOf k) (offsetOf s k)) f

theorem SafeTable.envelope_eq (h : SafeTable x s A) (hk : k < binCount s) :
    (envelope x s A.factors k).val = bin A k := by
  obtain ⟨hs,hc,_,_⟩ := h.shape
  have hp : 0 < stepSize s := by rw [hs];positivity
  have he : (k:ℤ) ≠ 2*(IntegerTable.half A:ℤ) := by omega
  rw [envelope,h.mass_ok _ (by simpa using h.offset_bound hk hp),IntegerTable.bin]
  simp only [sideOf,candidate,floor_word h.center,offsetOf,hs,ite_eq_right he,decide_eq_true_eq]
  have h₀ : (↑(k/2):ℤ) = ↑k/2 := by omega
  have h₁ : (k:ℤ)%2 = 0 ↔ k%2 = 0 := by omega
  simp only [Nat.cast_mul,h₀,h₁,ite_not,R,FixedPoint.Limbs.radix,unit,Nat.cast_pow,Nat.cast_ofNat]

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
