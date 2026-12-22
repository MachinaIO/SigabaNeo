import PE.ExpLUT.Practical.FastWords.Loop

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
/-- The inner while loop of the sequential reversal at a given depth.
A zero remaining depth returns the all-cleared carry. -/
def advance : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,j => if j &&& 2^k = 0 then j ^^^ 2^k else advance k (j ^^^ 2^k)

theorem flip_top {j : ℕ} (hj : j < 2^d) :
    j &&& 2^d = 0 ∧ j ^^^ 2^d = j+2^d ∧
    (j+2^d) &&& 2^d = 2^d ∧ (j+2^d) ^^^ 2^d = j := by
  have hm := Nat.mod_eq_of_lt hj
  have hn := Nat.div_eq_of_lt hj
  have hp : 0 < 2^d := by positivity
  have h₁ := (Nat.mod_add_div (j &&& 2^d) (2^d)).symm
  have h₂ := (Nat.mod_add_div (j ^^^ 2^d) (2^d)).symm
  have h₃ := (Nat.mod_add_div ((j+2^d) &&& 2^d) (2^d)).symm
  have h₄ := (Nat.mod_add_div ((j+2^d) ^^^ 2^d) (2^d)).symm
  simp only [Nat.and_mod_two_pow,Nat.and_div_two_pow,Nat.xor_mod_two_pow,Nat.xor_div_two_pow,
    Nat.add_mod_right,Nat.add_div_right _ hp,hm,hn,Nat.mod_self,Nat.div_self hp,
    Nat.zero_and,Nat.and_zero,Nat.xor_zero,Nat.zero_xor,Nat.and_self,Nat.xor_self,
    zero_add,add_zero,mul_one,mul_zero] at h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem advance_eq {j : ℕ} (hj : j < 2^d) : advance d j = carry d j := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih =>
    rw [advance,carry]
    by_cases h : j < 2^d
    · rw [ite_eq_left h,ite_eq_left (flip_top h).1,(flip_top h).2.1]
    · rw [pow_succ] at hj
      obtain ⟨i,hi,rfl⟩ : ∃ i, i < 2^d ∧ j = i+2^d := ⟨j-2^d,by omega,by omega⟩
      rw [ite_eq_right h,(flip_top hi).2.2.1,ite_eq_right (by positivity : (2:ℕ)^d ≠ 0),
        (flip_top hi).2.2.2,Nat.add_sub_cancel,ih hi]

theorem advance_rev {j : ℕ} (hj : j+1 < 2^d) : advance d (rev d j) = rev d (j+1) :=
  (advance_eq (rev_lt (show j < 2^d by omega))).trans (carry_rev hj)

def fused (inv : Bool) (a : RowC) (i : ℕ) :=
  let j := rev 32 i >>> 17
  if inv then a j else (a j).times (tableC 32768 14 j)

theorem fused_reads (inv : Bool) (a : RowC) {i : ℕ} (hi : i < 32768) :
    let j := rev 32 i >>> 17
    let val := fun r => if inv then a r else (a r).times (tableC 32768 14 r)
    fused inv a i = val j ∧ fused inv a j = val i ∧
      fused inv a i = swapSweep 15 val 32768 i := by
  have hi' : i < 2^15 := hi
  have hr : rev 15 i < 32768 := rev_lt hi'
  dsimp only
  simp only [fused,calendar_reverse hi,calendar_reverse hr,rev_twice hi']
  rw [show 32768 = 2^15 by rfl,swaps_complete _ hi']
  exact ⟨trivial,trivial,rfl⟩

theorem lane_arithmetic (w : ℕ → RowC) (x : RowC) {i b : ℕ} (hi : i < 2^k) :
    let lane := b*2^k+i
    let mask := lane &&& (2^k-1)
    let lo := 2*lane-mask
    let a := ascending w x k lo
    let y := (ascending w x k (lo+2^k)).times (w k mask)
    ascending w x (k+1) lo = a.plus y ∧
      ascending w x (k+1) (lo+2^k) = a.minus y := by
  obtain ⟨hm,hl,_⟩ := calendar_lane (b := b) hi
  have hb : 2^(k+1) ∣ b*2^(k+1) := dvd_mul_left _ _
  have hp : i < 2^(k+1) := by rw [pow_succ];omega
  have hq : i+2^k < 2^(k+1) := by rw [pow_succ];omega
  have hl' : (b*2^(k+1)+i)%2^(k+1) = i := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hb,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hp]
  have hh' : (b*2^(k+1)+i+2^k)%2^(k+1) = i+2^k := by
    rw [add_assoc,Nat.add_mod,Nat.mod_eq_zero_of_dvd hb,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hq]
  dsimp only
  rw [hl,hm]
  simp only [ascending,layer,hl',hh',Nat.add_mod_right,Nat.mod_eq_of_lt hi,Nat.add_sub_cancel,
    show b*2^(k+1)+i+2^k-(i+2^k) = b*2^(k+1) by omega,
    ite_eq_left hi,ite_eq_right (show ¬ i+2^k<2^k by omega),and_self]

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
