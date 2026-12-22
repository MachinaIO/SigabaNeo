import PE.ExpLUT.Practical.FastWords.Limb

namespace AdvancedEncryption.ExpLUT.Practical.FastWords
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open FastTransform
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

open FixedPoint.Limbs
open scoped Classical

structure State where
  out : Mag
  rem : Mag
  bad : Prop

def step (den : Mag) (b : ℕ) (x : State) : State :=
  let r := shiftIn x.rem b
  let take := x.rem.hi.val >>> 63 ≠ 0 ∨ ¬ less r den
  ⟨shiftIn x.out (if take then 1 else 0),if take then (sub r den).1 else r,
    x.bad ∨ x.out.hi.val >>> 63 ≠ 0⟩

def Agrees (x : State) (q : ℕ × ℕ) : Prop :=
  x.out.val = q.1%limit ∧ x.rem.val = q.2 ∧ (x.bad ↔ limit ≤ q.1)

theorem shift_mod (a : Mag) {b : ℕ} (h : b < 2) :
    (shiftIn a b).val = (2*a.val+b)%limit := by
  rw [← shifted_value a h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (shiftIn a b).bound]

theorem step_spec {x : State} {q : ℕ × ℕ} (den : Mag) (a : Agrees x q)
    (hr : q.2 < den.val) {b : ℕ} (hb : b < 2) :
    Agrees (step den b x) (restore den.val b q) := by
  obtain ⟨ho,he,hf⟩ := a
  have hv := shifted_value x.rem hb
  rw [he] at hv
  have h := restore_sub den (shiftIn x.rem b) (x.rem.hi.val >>> 63)
    (by change (shiftIn x.rem b).val + limit * _ < _;omega)
  rw [hv] at h
  have hx (i : ℕ) (hi : i < 2) :
      (shiftIn x.out i).val = (2*q.1+i)%limit ∧
      ((x.bad ∨ x.out.hi.val >>> 63 ≠ 0) ↔ limit ≤ 2*q.1+i) := by
    rw [shift_mod _ hi,top_bit,ho,hf]
    obtain ⟨h₁,h₂⟩ := restore_overflow q.1 i hi
    refine ⟨h₁,?_⟩
    rw [← h₂]
    unfold limit R FixedPoint.Limbs.radix
    omega
  unfold step restore Agrees
  simp only [h.1]
  split
  · rename_i ha
    exact ⟨(hx 1 (by decide)).1,h.2 ha,(hx 1 (by decide)).2⟩
  · rename_i ha
    have htop : x.rem.hi.val >>> 63 = 0 := by
      have hd := den.bound
      change den.val < limit at hd
      unfold limit R FixedPoint.Limbs.radix at *
      omega
    rw [htop,mul_zero,add_zero] at hv
    simpa only [add_zero] using And.intro (hx 0 (by decide)).1 (And.intro hv (hx 0 (by decide)).2)

/-- Push the indicated low k bits from most significant to least significant. -/
def divideLoop (den : Mag) : ℕ → ℕ → State
  | 0, _ => ⟨zeroPair,zeroPair,False⟩
  | k+1, n => step den (n%2) (divideLoop den k (n/2))

theorem divide_loop (den : Mag) (hd : 0 < den.val) (hn : n < 2^k) :
    Agrees (divideLoop den k n) (quotient den.val k n) := by
  induction k generalizing n with
  | zero =>
    rw [divideLoop,quotient]
    exact ⟨rfl,rfl,by change False ↔ limit ≤ 0; decide⟩
  | succ k ih =>
    rw [pow_succ] at hn
    have h : n/2 < 2^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr hn
    rw [divideLoop,quotient]
    exact step_spec den (ih h) (quotient_spec _ _ _ hd h).2 (Nat.mod_lt _ (by decide))

def division (a b : Mag) := divideLoop b 192 (a.val*R)

theorem division_spec (a b : Mag) (hb : 0 < b.val) :
    Agrees (division a b) (quotient b.val 192 (a.val*R)) :=
  divide_loop b hb (Nat.mul_lt_mul_of_pos_right a.bound (by decide : 0 < R))

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
