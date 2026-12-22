import PE.ExpLUT.Practical.CircuitFast.Emitter

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast.Emit
open Std Std.Tactic.BVDecide
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
variable {m n d w : ℕ}
open FastTransform
variable (σ : BVExpr.Assignment)
open FixedPoint
namespace ZExpr

/-- The selector width need not propagate into the selected value. -/
def branch (x a b : ZExpr) : ZExpr :=
  let k := max a.bits b.bits
  let guard : BVExpr (k+1) := mask (k+1) x.term
  ⟨k,mux guard (extend a.term (by dsimp [k];omega)) (extend b.term (by dsimp [k];omega))⟩

theorem branch_ok (x a b : ZExpr) :
    (branch x a b).value σ = if x.value σ < 0 then a.value σ else b.value σ := by
  simp only [value,branch,mux_ok,mask_ok,apply_ite BitVec.toInt,extend_ok]
  cases h : (x.term.eval σ).msb
  · have l := BitVec.toInt_eq_toNat_of_msb h
    simp [l]
  · simp [BitVec.toInt_neg_of_msb_true h,BitVec.msb_allOnes (Nat.succ_pos _)]

def trial (x : ZExpr) : ℕ → ZExpr → ZExpr
  | 0,r => r
  | k+1,r =>
    let s := r.plus (.lit (2^k))
    trial x k (branch (x.minus (s.prod s)) r s)

theorem trial_ok (x : ZExpr) (k : ℕ) (r : ZExpr) (i : ℕ) (h : r.value σ = i) :
    (trial x k r).value σ = (search (x.value σ).toNat k i : ℤ) := by
  induction k generalizing i r with
  | zero => exact h
  | succ k ih =>
    rw [trial,search]
    apply ih
    simp only [branch_ok,minus_ok,prod_ok,plus_ok,h,lit_ok]
    have l : (0:ℕ) < (i+2^k)^2 := by positivity
    have e : ((i:ℤ)+2^k)*((i:ℤ)+2^k) = ((↑((i+2^k)^2 : ℕ)):ℤ) := by push_cast;ring
    rw [e]
    have cast : ((2^k:ℕ):ℤ) = 2^k := by norm_cast
    split <;> split <;> omega

def root (x : ZExpr) :=
  let y := x.prod (.lit (2^64))
  trial y (y.bits+1) (.lit 0)

theorem trial_root (y : ZExpr) :
    (trial y (y.bits+1) (.lit 0)).value σ = (isqrt (y.value σ).toNat : ℤ) := by
  rw [trial_ok σ y _ _ 0 (by simp [lit_ok]),isqrt_eq]
  apply congrArg Int.ofNat
  apply Nat.eq_sqrt'.mpr
  apply search_spec
  · simp
  rw [zero_add]
  have b := bound σ y
  apply Nat.lt_of_lt_of_le _ (Nat.le_self_pow (by decide : 2 ≠ 0) (2^(y.bits+1)))
  rw [pow_succ]
  have := Nat.two_pow_pos y.bits
  omega

theorem root_ok (x : ZExpr) :
    (root x).value σ = (sqrtRaw 64 (x.value σ).toNat : ℤ) := by
  simp only [root,trial_root,prod_ok,lit_ok,sqrtRaw]
  have h : (value σ x * 2^64).toNat = (value σ x).toNat * 2^64 := by norm_num; omega
  rw [h]

end ZExpr

end
end ExpLUTSaved.KeyNet.Fast.Emit
