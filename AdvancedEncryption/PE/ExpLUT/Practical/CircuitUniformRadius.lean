import PE.ExpLUT.Practical.CircuitUniformCompact

/-! The half-angle construction is contractive. Each rounded product adds
at most four units to an integer radius bound. Even at the maximum fitted
dimension, every root component fits in 65 magnitude bits. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Binary
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Turing.MultiTapeTM ComputableTidilyInPolyTime
open Tables
variable {A : Type} {E : A ↪ List Bool}

local notation "U" => ((2:ℤ)^64)
def norm2 (z : Point) := z.1^2+z.2^2

theorem half_square (a : ℤ) (ha : 0 ≤ a) : 2*(halfQ a)^2 ≤ a*U := by
  let q := FixedPoint.div 64 a (2*U)
  have h : 0 ≤ q := Int.tdiv_nonneg (by positivity) (by positivity)
  have g : q*2 ≤ a := by
    unfold q FixedPoint.div
    rw [Int.tdiv_eq_ediv_of_nonneg (by positivity),Int.mul_ediv_mul_of_pos_left _ _ (by positivity)]
    exact Int.ediv_mul_le _ (by decide)
  have e : (halfQ a)^2 ≤ q*U := by
    have b := Nat.sqrt_le (q.toNat*2^64)
    rw [halfQ,sqrtQ,FixedPoint.sqrtRaw,FixedPoint.isqrt_eq,pow_two,←Int.toNat_of_nonneg h]
    exact_mod_cast b
  linarith

theorem primitive_norm (d : ℕ) : norm2 (primitive d) ≤ U^2 := by
  cases d with
  | zero => decide
  | succ d =>
    have l := (primitive_bound d).1
    rw [primitive,norm2]
    dsimp only
    have a := half_square (U+(primitive d).1) (by omega)
    have b := half_square (U-(primitive d).1) (by omega)
    linarith

private theorem round_error (x y : ℤ) :
    |FixedPoint.mul 64 x y*U-x*y| ≤ U := by
  have a := Int.tdiv_mul_add_tmod (x*y) U
  have b : ((x*y).tmod U).natAbs < 2^64 := by
    rw [Int.natAbs_tmod]
    exact Nat.mod_lt _ (by decide)
  unfold FixedPoint.mul
  rw [abs_le]
  omega

private theorem single (x y h : ℤ) (hx : x^2 ≤ (h*U)^2) (hh : 0 ≤ h)
    (e : |y*U-x| ≤ 2*U) :
    (y*U)^2 ≤ x^2+4*h*U^2+4*U^2 := by
  have b := abs_le_of_sq_le_sq' hx (by positivity)
  have f := abs_le.mp e
  have l : x*(y*U-x) ≤ h*U*(2*U) := by
    have z := mul_le_mul (abs_le.mpr b) e (abs_nonneg _) (by positivity)
    rw [←abs_mul] at z
    exact (le_abs_self _).trans z
  have g := sq_le_sq' f.1 f.2
  linarith

theorem product_norm (z w : Point) (h : ℤ) (hh : 0 ≤ h)
    (a : norm2 z ≤ h^2) (b : norm2 w ≤ U^2) :
    norm2 (Tables.product z w) ≤ (h+4)^2 := by
  let x := z.1*w.1-z.2*w.2
  let y := z.1*w.2+z.2*w.1
  have l : x^2+y^2 ≤ (h*U)^2 := by
    rw [mul_pow,show x^2+y^2 = norm2 z * norm2 w by unfold x y norm2; ring]
    exact mul_le_mul a b (by unfold norm2; positivity) (by positivity)
  have u := single x (Tables.product z w).1 h (by linarith [sq_nonneg y]) hh (by
    have i := abs_le.mp (round_error z.1 w.1)
    have j := abs_le.mp (round_error z.2 w.2)
    unfold x Tables.product
    dsimp only
    rw [abs_le]; constructor <;> linarith)
  have v := single y (Tables.product z w).2 h (by linarith [sq_nonneg x]) hh (by
    have i := abs_le.mp (round_error z.1 w.2)
    have j := abs_le.mp (round_error z.2 w.1)
    unfold y Tables.product
    dsimp only
    rw [abs_le]; constructor <;> linarith)
  unfold norm2
  linarith

theorem norm_power (d i : ℕ) : norm2 (power d i) ≤ (U+4*i)^2 := by
  induction i with
  | zero => change norm2 (2^64,0) ≤ _; norm_num [norm2]
  | succ i ih =>
    rw [power,Function.iterate_succ_apply']
    have a := product_norm (power d i) (primitive d) (U+4*i) (by positivity) ih (primitive_norm d)
    rw [show U+4*(↑(i+1:ℕ):ℤ) = U+4*i+4 by push_cast; ring]
    exact a

theorem small_power (d i : ℕ) (h : i ≤ 32768) : height (power d i) ≤ 65 := by
  have g := norm_power d i
  unfold norm2 at g
  have a := abs_le_of_sq_le_sq' ((le_add_of_nonneg_right (sq_nonneg _)).trans g) (by positivity)
  have b := abs_le_of_sq_le_sq' ((le_add_of_nonneg_left (sq_nonneg _)).trans g) (by positivity)
  exact max_le (Nat.size_le.mpr (by omega)) (Nat.size_le.mpr (by omega))

theorem small_roots {p : Params} (h : FinitePE.Fits p) (d : ℕ) (j i : Fin p.n) :
    height (roots p d j i) ≤ 65 := by
  rw [←coordinates_eq,coordinates]
  rw [←turn_eq,quarter_size]
  apply small_power
  have hn := h.dimension
  by_cases l : p.n/2 = 0
  · rw [l,Nat.mod_zero]
    have u := Nat.mod_lt ((2*j.val+1)*i.val) (by have := h.hn; omega : 0 < 2*p.n)
    omega
  · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero l)).le.trans (by omega)

def rotation {p : Params} (h : FinitePE.Fits p) (J : KeyNet.InputData p) (d : ℕ) :
    Param.Rotation J :=
  ⟨roots p d,fun j i => (small_roots h d j i).trans (by unfold KeyNet.Data.bits; omega)⟩

end ExpLUTSaved.Uniform.Binary
