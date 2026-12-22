import PE.ExpLUT.Practical.StrictChecks

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

/-- Reverse exactly d low bits. Indices above the row are never read. -/
def rev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, j => 2 * rev d (j % 2^d) + j / 2^d

theorem rev_low {j : ℕ} (hj : j < 2^d) : rev (d+1) j = 2*rev d j := by
  rw [rev,Nat.mod_eq_of_lt hj,Nat.div_eq_of_lt hj,add_zero]

theorem rev_high {j : ℕ} (hj : j < 2^d) :
    rev (d+1) (j+2^d) = 2*rev d j + 1 := by
  rw [rev,Nat.add_mod_right,Nat.add_div_right _ (by positivity),Nat.mod_eq_of_lt hj,
    Nat.div_eq_of_lt hj,zero_add]

theorem rev_lt {j : ℕ} (hj : j < 2^d) : rev d j < 2^d := by
  induction d generalizing j with
  | zero => simp [rev]
  | succ d ih =>
    rw [pow_succ] at hj ⊢
    by_cases h : j < 2^d
    · rw [rev_low h];have := ih h;omega
    · obtain ⟨i,hi,rfl⟩ : ∃ i, i < 2^d ∧ j = i + 2^d := ⟨j-2^d,by omega,by omega⟩
      rw [rev_high hi];have := ih hi;omega

theorem rev_double {j b : ℕ} (hj : j < 2^d) (hb : b < 2) :
    rev (d+1) (2*j+b) = rev d j + b*2^d := by
  induction d generalizing j with
  | zero =>
    have h : j = 0 := by simpa using hj
    simp [rev,h]
  | succ d ih =>
    rw [pow_succ] at hj ⊢
    by_cases h : j < 2^d
    · rw [rev_low (by rw [pow_succ];omega : 2*j+b < 2^(d+1)),ih h,rev_low h]
      ring
    · obtain ⟨i,hi,rfl⟩ : ∃ i, i < 2^d ∧ j = i + 2^d := ⟨j-2^d,by omega,by omega⟩
      rw [show 2*(i+2^d)+b=2*i+b+2^(d+1) by rw [pow_succ];ring,
        rev_high (by rw [pow_succ];omega : 2*i+b < 2^(d+1)),ih hi,rev_high hi]
      ring

theorem rev_twice {j : ℕ} (hj : j < 2^d) : rev d (rev d j) = j := by
  induction d generalizing j with
  | zero => simp [rev];omega
  | succ d ih =>
    rw [pow_succ] at hj
    by_cases h : j < 2^d
    · rw [rev_low h,← Nat.add_zero (2*rev d j),rev_double (rev_lt h) (by decide),ih h]
      simp
    · obtain ⟨i,hi,rfl⟩ : ∃ i, i < 2^d ∧ j = i + 2^d := ⟨j-2^d,by omega,by omega⟩
      rw [rev_high hi,rev_double (rev_lt hi) (by decide),ih hi,one_mul]

/-- Carry from the high bit downward, counting a successful increment once. -/
def carry : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, j => if j < 2^d then j + 2^d else carry d (j - 2^d)

theorem carry_rev {j : ℕ} (hj : j+1 < 2^d) : carry d (rev d j) = rev d (j+1) := by
  induction d generalizing j with
  | zero => simp at hj
  | succ d ih =>
    rw [pow_succ] at hj
    let i := j/2
    have hi : i < 2^d := by unfold i;omega
    have hr := rev_lt hi
    rcases show j = 2*i ∨ j = 2*i+1 by unfold i;omega with h|h
    · conv => lhs; rw [h, ← Nat.add_zero (2*i),rev_double hi (by decide)]
      rw [h,rev_double hi (by decide),carry,zero_mul,add_zero,one_mul,ite_eq_left hr]
    · have hi' : i+1 < 2^d := by omega
      conv => rhs; rw [show j+1=2*(i+1)+0 by omega,rev_double hi' (by decide)]
      rw [h,rev_double hi (by decide),carry,zero_mul,add_zero,one_mul,
        ite_eq_right (by omega),Nat.add_sub_cancel,ih hi']

abbrev RowData := ℕ → ℂ
abbrev Twiddle := ℕ → ℕ → ℂ

def select (j half : ℕ) (x y : ℂ) := if j < half then x+y else x-y

/-- Successive stages over a contiguous segment. The two children have
already completed all smaller spans when the parent reads their outputs. -/
def stages (w : Twiddle) (x : RowData) : ℕ → ℕ → ℕ → ℂ
  | 0, base, _ => x base
  | d+1, base, j =>
    let i := j % 2^d
    select j (2^d) (stages w x d base i)
      (LDL.times 64 (stages w x d (base+2^d) i) (w d i))

/-- Radix two on even and odd subsequences. -/
def radix (w : Twiddle) : ℕ → RowData → ℕ → ℂ
  | 0, x, _ => x 0
  | d+1, x, j =>
    let i := j % 2^d
    select j (2^d) (radix w d (fun l => x (2*l)) i)
      (LDL.times 64 (radix w d (fun l => x (2*l+1)) i) (w d i))

theorem stages_radix (w : Twiddle) (x z : RowData) (base : ℕ)
    (h : ∀ i < 2^d, z (base+i) = x (rev d i)) (j : ℕ) :
    stages w z d base j = radix w d x j := by
  induction d generalizing x base j with
  | zero => simpa [stages,radix,rev] using h 0 (by decide)
  | succ d ih =>
    rw [stages,radix]
    rw [ih (fun l => x (2*l)) base ?_,ih (fun l => x (2*l+1)) (base+2^d) ?_]
    swap
    · intro i hi
      rw [h i (by rw [pow_succ];omega),rev_low hi]
    · intro i hi
      rw [show base+2^d+i=base+(i+2^d) by omega,h _ (by rw [pow_succ];omega),rev_high hi]

theorem reordered (w : Twiddle) (x : RowData) (j : ℕ) :
    stages w (fun i => x (rev d i)) d 0 j = radix w d x j :=
  stages_radix w x _ 0 (by simp) j

/-- Thread number in a calendar stage expressed by its block and local offset. -/
theorem thread_pair {b i : ℕ} (hi : i < 2^d) :
    let lane := b*2^d+i
    lane % 2^d = i ∧ 2*lane-i = b*2^(d+1)+i ∧ 2*lane-i+2^d = b*2^(d+1)+i+2^d := by
  have he : 2*(b*2^d+i)-i = b*2^(d+1)+i := by rw [pow_succ,←mul_assoc]; omega
  exact ⟨by rw [Nat.mul_comm b (2^d),Nat.mul_add_mod,Nat.mod_eq_of_lt hi],he,
    congrArg (·+2^d) he⟩

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
