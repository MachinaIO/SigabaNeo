import PE.ExpLUT.Practical.Strict.Series

namespace AdvancedEncryption.ExpLUT.Practical.Source.Strict
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {ι κ : Type} [Fintype ι] [Fintype κ]
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m d : ℕ}
variable {s γ K L U e t h g b δ : ℝ}

open Finset

def rotate (p : Params) (k : ℕ) (hn : 0 < p.n) (j : Fin p.n) : Fin p.n :=
  ⟨((4*k+1)*j.val + 2*k)%p.n, Nat.mod_lt _ hn⟩

def shuffle (hn : p.n = 2*2^d) (k : ℕ) : Equiv.Perm (Fin p.n) := by
  have h : 0 < p.n := by rw [hn]; positivity
  let f := rotate p k h
  have hi : Function.Injective f := by
    intro i j hij
    have hx : Nat.Coprime (4*k+1) 2 := Nat.coprime_two_right.mpr ⟨2*k,by ring⟩
    have hc : Nat.Coprime (4*k+1) p.n := by rw [hn];exact hx.mul_right (hx.pow_right d)
    have he : (4*k+1)*i.val+2*k ≡ (4*k+1)*j.val+2*k [MOD p.n] := congrArg Fin.val hij
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hc.symm
      (Nat.ModEq.add_right_cancel' (2*k) he)).eq_of_lt_of_lt i.isLt j.isLt)
  exact Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩

theorem shifted_root (hn : p.n = 2*2^d) (k : ℕ) (j i : Fin p.n) :
    idealRoots p d (shuffle hn k j) i =
      (tone (2^d)^k)^((2*j.val+1)*i.val)*idealRoots p d j i := by
  rw [tone_eq,factor_root hn,factor_root hn,pow_right_comm _ i.val,pow_right_comm _ i.val j.val]
  change exactRoot d ^ i.val * ((exactRoot d ^ 2)^(((4*k+1)*j.val+2*k)%p.n))^i.val = _
  rw [← pow_eq_pow_mod _ (primitive_sq hn).pow_eq_one]
  simp only [← pow_mul,← pow_add]
  congr 1
  ring

structure Mix (P : Profile p) (d : ℕ) (t : ℝ) where
  c : ℕ → ℂ
  perm : ℕ → Equiv.Perm (Fin p.n)
  cost : ∑ k ∈ range (2^d), ‖c k‖ ≤ t
  err : ∀ j i, P.roots j i - idealRoots p d j i =
    ∑ k ∈ range (2^d), c k * idealRoots p d (perm k j) i

def roots_mix (hn : p.n = 2*2^d) (hr : P.roots = quantizedRoots p d)
    (hc : ∑ k ∈ range (2^d), ‖coef (2^d) (rel d) k‖ ≤ ((2^d:ℕ):ℝ)*t) :
    Mix P d t := by
  let a := (2^d:ℕ)
  have hp : 0 < a := by unfold a;positivity
  have hm : (a:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨fun k => coef a (rel d) k / a, shuffle hn, ?_, ?_⟩
  · simp only [norm_div,Complex.norm_natCast,← sum_div]
    rw [div_le_iff₀ (by positivity),mul_comm t]; exact hc
  intro j i
  let l := (2*j.val+1)*i.val
  have he : P.roots j i - idealRoots p d j i = rel d (l%a)*idealRoots p d j i := by
    have hd : p.n/2 = a := by rw [hn]; unfold a;omega
    have hdiv : a ∣ 2*p.n := by rw [hn];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    rw [hr,quantizedRoots,idealRoots]
    rw [hd,Nat.mod_mod_of_dvd _ hdiv]
    let g := Complex.I^(l%(2*p.n)/a)
    let x := exactRoot d^(l%a)
    let y := power (l%a) (primitive d)
    change g*y-g*x=conj x*(y-x)*(g*x)
    linear_combination -(g*(y-x)) * unimodular x (by simp [x,norm_pow,unit_root])
  rw [he]
  simp_rw [shifted_root hn,← mul_assoc, div_mul_eq_mul_div]
  rw [← sum_div,← sum_mul,invert hp, mul_assoc,mul_div_cancel_left₀ _ hm]

def calendar_mix : Mix calendarProfile 14 (129/10^14) :=
  roots_mix rfl rfl rel_calendar

end
end AdvancedEncryption.ExpLUT.Practical.Source.Strict
