import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import PE.ExpLUT.Practical.CircuitUniformSelectInstances
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Binary
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Turing.MultiTapeTM ComputableInPolyTime
open Tables FixedPoint
variable {A : Type} {E : A ↪ List Bool} {a b : A → ℤ}

/-! Polynomial-time signed arithmetic on binary integers, with truncating
division and the zero-divisor convention of the project. -/
theorem signed_div (x y : ℤ) :
    x.tdiv y = (x.sign*y.sign) * (↑(x.natAbs/y.natAbs) : ℤ) := by
  rw [←Int.sign_mul_natAbs (x.tdiv y),Int.sign_tdiv,Int.natAbs_tdiv]
  change _ * (↑(x.natAbs/y.natAbs) : ℤ) = _
  split
  · next h => simp only [Nat.div_eq_of_lt h,Int.natCast_zero,mul_zero]
  · rfl

theorem trunc_pt (x : ComputableInPolyTime a E encIntBin)
    (y : ComputableInPolyTime b E encIntBin) :
    ComputableInPolyTime (fun t => (a t).tdiv (b t)) E encIntBin := by
  simp only [signed_div]
  exact intBin_mul' (intBin_mul' (intBin_sign.comp x) (intBin_sign.comp y))
    (intBin_natCast.comp (binary_div' (intBin_natAbs.comp x) (intBin_natAbs.comp y)))

theorem mul_pt (x : ComputableInPolyTime a E encIntBin)
    (y : ComputableInPolyTime b E encIntBin) :
    ComputableInPolyTime (fun t => FixedPoint.mul 64 (a t) (b t)) E encIntBin :=
  trunc_pt (intBin_mul' x y) (const _)

theorem div_pt (x : ComputableInPolyTime a E encIntBin)
    (y : ComputableInPolyTime b E encIntBin) :
    ComputableInPolyTime (fun t => FixedPoint.div 64 (a t) (b t)) E encIntBin :=
  trunc_pt (intBin_mul' x (const _)) y

theorem sqrt_pt (x : ComputableInPolyTime a E encIntBin) :
    ComputableInPolyTime (fun t => sqrtQ (a t)) E encIntBin := by
  simp only [sqrtQ,sqrtRaw,isqrt_eq]
  exact intBin_natCast.comp (binary_sqrt' (binary_mul' (intBin_toNat.comp x) (const _)))

theorem half_pt (x : ComputableInPolyTime a E encIntBin) :
    ComputableInPolyTime (fun t => halfQ (a t)) E encIntBin :=
  sqrt_pt (div_pt x (const _))

abbrev encPoint := encPair encIntBin encIntBin
def nextPoint (z : Point) := (halfQ (2^64+z.1),halfQ (2^64-z.1))

theorem next_pt : ComputableInPolyTime nextPoint encPoint encPoint :=
  prod (half_pt (intBin_add' (const _) (fst _ _))) (half_pt (intBin_sub' (const _) (fst _ _)))

theorem half_bound (z : ℤ) (l : z.natAbs ≤ 2*2^64) : (halfQ z).natAbs ≤ 2^64 := by
  have e : ((FixedPoint.div 64 z (2*2^64)).toNat) ≤ 2^64 := by
    refine le_trans (show _ ≤ (FixedPoint.div 64 z (2*2^64)).natAbs by omega) ?_
    rw [FixedPoint.div,Int.natAbs_tdiv,Int.natAbs_mul]
    change z.natAbs*2^64/(2*2^64) ≤ 2^64
    exact Nat.div_le_of_le_mul (by omega)
  rw [halfQ,sqrtQ,sqrtRaw,isqrt_eq,Int.natAbs_natCast]
  by_contra! lt
  exact (Nat.not_lt_of_ge ((Nat.sqrt_le _).trans (Nat.mul_le_mul_right _ e)))
    (Nat.mul_lt_mul_of_lt_of_lt lt lt)

theorem primitive_iter (d : ℕ) : nextPoint^[d] (0,2^64) = primitive d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply',ih]; rfl

theorem primitive_bound (d : ℕ) :
    (primitive d).1.natAbs ≤ 2^64 ∧ (primitive d).2.natAbs ≤ 2^64 := by
  induction d with
  | zero => exact ⟨by decide,by decide⟩
  | succ d ih =>
    rw [primitive]
    exact ⟨half_bound _ (by omega),half_bound _ (by omega)⟩

theorem primitive_pt : ComputableInPolyTime primitive encUnary encPoint := by
  rw [show primitive = (fun d => nextPoint^[d] (0,2^64)) from funext fun d => (primitive_iter d).symm]
  apply ComputableInPolyTime.iterate id' (const _) next_pt (.const 199)
  intro x i _
  rw [primitive_iter]
  have h := Nat.size_le_size (primitive_bound i).1
  have j := Nat.size_le_size (primitive_bound i).2
  simp only [encPoint,length_encPair,length_encIntBin,Nat.size_pow] at *
  omega

end ExpLUTSaved.Uniform.Binary
