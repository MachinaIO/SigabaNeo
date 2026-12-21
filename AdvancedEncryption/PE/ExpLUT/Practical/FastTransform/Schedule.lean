import PE.ExpLUT.Practical.FastTransform.RawStages

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

theorem rev_pad {i : ℕ} (hi : i < 2^d) (k : ℕ) :
    rev (d+k) i = 2^k * rev d i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : i < 2^(d+k) := hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [← Nat.add_assoc,rev_low h,ih,pow_succ',mul_assoc]

/-- Calendar reorder uses the upper fifteen bits of the reversed word. -/
theorem calendar_reverse {i : ℕ} (hi : i < 32768) :
    rev 32 i >>> 17 = rev 15 i := by
  rw [Nat.shiftRight_eq_div_pow,show 32 = 15+17 by rfl,rev_pad (d := 15) hi,
    Nat.mul_div_cancel_left _ (by positivity)]

def pairLeader (d i : ℕ) := min i (rev d i)

/-- Exactly one retained lane for each pair, including fixed points. -/
theorem leader_unique {i : ℕ} (hi : i < 2^d) {j : ℕ} (hj : j < 2^d) :
    (j ≤ rev d j ∧ (j = i ∨ rev d j = i)) ↔ j = pairLeader d i := by
  unfold pairLeader
  constructor
  · rintro ⟨hl,e|e⟩
    · subst j;exact (min_eq_left hl).symm
    · subst i;rw [rev_twice hj,min_eq_right hl]
  · intro e
    rcases le_total i (rev d i) with h|h
    · rw [min_eq_left h] at e
      subst j;exact ⟨h,Or.inl rfl⟩
    · rw [min_eq_right h] at e
      subst j;rw [rev_twice hi]
      exact ⟨h,Or.inr rfl⟩

def swapWord (inv : Bool) (r x : Words) (i : ℕ) :=
  if inv then x i else cmul (x i) (r i)

/-- Fusing twist with the swap reads the root at the source index for
each destination. The second output is omitted for a fixed point. -/
theorem swap_pair (inv : Bool) (r x : Words) {i : ℕ} (hi : i < 2^d) :
    let out := fun j => swapWord inv r x (rev d j)
    out i = swapWord inv r x (rev d i) ∧ out (rev d i) = swapWord inv r x i := by
  simp [rev_twice hi]

theorem calendar_lane {b i : ℕ} (hi : i < 2^k) :
    let lane := b*2^k+i
    let mask := lane &&& (2^k-1)
    mask = i ∧ 2*lane-mask = b*2^(k+1)+i ∧ 2*lane-mask+2^k = b*2^(k+1)+i+2^k := by
  obtain ⟨h,h₁,h₂⟩ := thread_pair (b := b) hi
  dsimp only
  rw [Nat.and_two_pow_sub_one_eq_mod,h]
  exact ⟨rfl,h₁,h₂⟩

/-- Dividing the destination by the span and taking its low bits
recovers both loop indices. No two butterfly lanes write the same word. -/
theorem recover_lane {b i t : ℕ} (hi : i < 2^k) (ht : t < 2) :
    let dest := b*2^(k+1)+i+t*2^k
    dest / 2^(k+1) = b ∧ dest % 2^k = i := by
  have hl : i+t*2^k < 2^(k+1) := by
    rw [pow_succ]
    interval_cases t <;> simp <;> omega
  dsimp only
  constructor
  · rw [Nat.add_assoc,Nat.mul_comm b, Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hl,add_zero]
  · rw [Nat.add_mul_mod_self_right,pow_succ',←Nat.mul_assoc,Nat.mul_comm (b*2),
      Nat.mul_add_mod,Nat.mod_eq_of_lt hi]

theorem stage_pair (r x : Words) (base : ℕ) {i : ℕ} (hi : i < 2^k) :
    let a := rawStages n r x k base i
    let b := cmul (rawStages n r x k (base+2^k) i) (r (i*(2*n/2^(k+1))))
    rawStages n r x (k+1) base i = plusC a b ∧
    rawStages n r x (k+1) base (i+2^k) = IntegerLDL.sub a b := by
  simp only [rawStages,Nat.add_mod_right,Nat.mod_eq_of_lt hi,ite_eq_left hi,
    ite_eq_right (show ¬ i+2^k < 2^k by omega),and_self]

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
