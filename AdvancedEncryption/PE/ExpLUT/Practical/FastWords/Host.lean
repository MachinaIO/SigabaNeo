import PE.ExpLUT.Practical.FastWords.Scalar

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
open FixedPoint.Limbs

def hostHigh (x y : U) : ℕ :=
  let a := x.val >>> 32
  let b := x.val &&& (2^32-1)
  let c := y.val >>> 32
  let d := y.val &&& (2^32-1)
  let t := a*d+((b*d) >>> 32)
  a*c+(t >>> 32)+((b*c+(t &&& (2^32-1))) >>> 32)

def partialFits (x y : U) : Prop :=
  let a := x.val / 2^32
  let b := x.val % 2^32
  let c := y.val / 2^32
  let d := y.val % 2^32
  let t := a*d+(b*d)/2^32
  b*d < R ∧ t < R ∧ b*c+t%2^32 < R ∧ hostHigh x y < R

theorem half_mul {a b : ℕ} (ha : a < 2^32) (hb : b < 2^32) :
    a*b ≤ (2^32-1)*(2^32-1) :=
  Nat.mul_le_mul (by omega) (by omega)

theorem recombine (a b c d M t u : ℕ)
    (ht : t = a*d+b*d/M) (hu : u = b*c+t%M) :
    (b+M*a)*(d+M*c) = (b*d)%M + M*(u%M) + M*M*(a*c+t/M+u/M) := by
  calc
    _ = b*d + M*(a*d+b*c) + M*M*(a*c) := by ring
    _ = (b*d)%M + M*(b*c + t) + M*M*(a*c) := by
      rw [ht]
      conv => lhs; lhs; lhs; rw [← Nat.mod_add_div (b*d) M]
      ring
    _ = (b*d)%M + M*u + M*M*(a*c+t/M) := by
      rw [hu]
      conv => lhs; lhs; rhs; rhs; rhs; rw [← Nat.mod_add_div t M]
      ring
    _ = _ := by
      conv => lhs; lhs; rhs; rhs; rw [← Nat.mod_add_div u M]
      ring

theorem host_high (x y : U) : hostHigh x y = (wide x y).hi.val ∧ partialFits x y := by
  let M := 2^32
  let a := x.val/M
  let b := x.val%M
  let c := y.val/M
  let d := y.val%M
  let t := a*d+(b*d)/M
  let u := b*c+t%M
  let z := a*c+t/M+u/M
  have hz : hostHigh x y = z := by
    simp only [hostHigh,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
    rfl
  have h : x.val*y.val = (b*d)%M + M*(u%M) + R*z := by
    have hx : x.val = b+M*a := (Nat.mod_add_div _ _).symm
    have hy : y.val = d+M*c := (Nat.mod_add_div _ _).symm
    rw [hx,hy,show R=M*M by unfold M; decide]
    exact recombine a b c d M t u rfl rfl
  have he : z = (wide x y).hi.val := by
    change z = x.val*y.val/R
    rw [h,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt,zero_add]
    unfold R FixedPoint.Limbs.radix M
    omega
  have ha : a < 2^32 := by
    have := x.isLt
    unfold FixedPoint.Limbs.radix at this;unfold a M;omega
  have hc : c < 2^32 := by
    have := y.isLt
    unfold FixedPoint.Limbs.radix at this;unfold c M;omega
  have hb : b < 2^32 := Nat.mod_lt _ (by decide)
  have hd : d < 2^32 := Nat.mod_lt _ (by decide)
  refine ⟨hz.trans he,?_,?_,?_,(hz.trans he).trans_lt (wide x y).hi.isLt⟩
  · exact (half_mul hb hd).trans_lt (by decide)
  · change a*d+b*d/2^32 < 2^64
    have := half_mul ha hd
    have := half_mul hb hd
    omega
  · change b*c+t%2^32 < 2^64
    have := half_mul hb hc
    omega

theorem pair_add (a b : Mag) :
    (add a b).1 = ⟨a.lo+b.lo,a.hi+b.hi+if (a.lo+b.lo).val < a.lo.val then 1 else 0⟩ := by
  simp only [FixedPoint.Limbs.add,addWord]
  split <;> simp

theorem pair_sub (a b : Mag) :
    (sub a b).1 = ⟨a.lo-b.lo,a.hi-b.hi-if a.lo.val < b.lo.val then 1 else 0⟩ := by
  simp only [FixedPoint.Limbs.sub,subWord]
  split <;> simp

theorem sticky (x y : Q) :
    (x.bad ∨ y.bad) →
    (x.plus y).bad ∧ (x.minus y).bad ∧ (x.times y).bad ∧ (x.over y).bad := by
  intro h
  have hp (t : Q) (ht : x.bad ∨ t.bad) : (x.plus t).bad := by
    unfold Q.plus
    split
    · exact Or.imp_right (fun e => Or.inl e) ht
    · split <;> exact ht
  exact ⟨hp y h,hp y.flip h,Or.imp_right (fun e => Or.inl e) h,Or.imp_right (fun e => Or.inl e) h⟩

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
