import PE.ExpLUT.Practical.CircuitUniformCost

/-! Compute the public Q64 roots, covariance coefficients and sampler
widths from integers and rationals. Powers are shared across all entries of
the root matrix. Ideal complex roots and the comparison law are absent. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Tables
open SpectralSampler PreimageSampling FixedPoint
variable {p : Params}

def raw (x : ℚ) :=
  let a := x*2^64
  if 0 ≤ a then ⌊a⌋ else -⌊-a⌋

theorem raw_ok (x : ℚ) : decode 64 (raw x) = quantize 64 x := by
  unfold raw quantize trunc
  dsimp only
  rw [show (x:ℝ)*2^64 = ((x*2^64:ℚ):ℝ) by push_cast; rfl]
  simp only [Rat.cast_nonneg, Rat.floor_cast, ← Rat.cast_neg, Rat.floor_cast]

def sigma (x : ℚ) := ⌊x * BlockSampler.IntegerTable.unit⌋.toNat

theorem sigma_ok (x : ℚ) :
    sigma x = ⌊(x:ℝ) * BlockSampler.IntegerTable.unit⌋₊ := by
  rw [←Int.floor_toNat,show (x:ℝ)*BlockSampler.IntegerTable.unit =
    ((x * BlockSampler.IntegerTable.unit : ℚ):ℝ) by push_cast; rfl,Rat.floor_cast]
  rfl

def sqrtQ (z : ℤ) : ℤ := sqrtRaw 64 z.toNat

theorem sqrt_ok (z : ℤ) : decode 64 (sqrtQ z) = root 64 (decode 64 z) := by
  unfold sqrtQ
  rw [←root_decode]
  by_cases l : 0 ≤ z
  · rw [Int.toNat_of_nonneg l]
  have hn : decode 64 z * (2^64)^2 ≤ 0 := by
    unfold decode
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (by exact_mod_cast le_of_not_ge l) (by positivity)) (by positivity)
  rw [Int.toNat_eq_zero.mpr (le_of_not_ge l)]
  rw [root,root,Nat.floor_of_nonpos hn]
  simp [decode]

theorem div_ok (a b : ℤ) :
    decode 64 (FixedPoint.div 64 a b) = quantize 64 (decode 64 a / decode 64 b) := by
  by_cases e : b = 0
  · subst b
    simp [FixedPoint.div,decode,quantize,trunc]
  exact FixedPoint.div_eq _ _ _ e

def halfQ (a : ℤ) := sqrtQ (FixedPoint.div 64 a (2*2^64))

theorem half_ok (a : ℤ) : decode 64 (halfQ a) = ConcreteSpectral.half (decode 64 a) := by
  rw [halfQ,sqrt_ok,div_ok,show decode 64 (2*2^64) = 2 by norm_num [decode]]
  rfl

abbrev Point := ℤ × ℤ
noncomputable def value (z : Point) : ℂ := ⟨decode 64 z.1,decode 64 z.2⟩

def primitive : ℕ → Point
  | 0 => (0,2^64)
  | i+1 =>
    let x := (primitive i).1
    (halfQ (2^64 + x),halfQ (2^64 - x))

theorem primitive_ok (d : ℕ) : value (primitive d) = ConcreteSpectral.primitive d := by
  induction d with
  | zero => apply Complex.ext <;> norm_num [value,primitive,ConcreteSpectral.primitive,decode]
  | succ d ih =>
    have a : decode 64 (2^64) = 1 := by norm_num [decode]
    rw [primitive,ConcreteSpectral.primitive,←ih]
    apply Complex.ext <;> simp only [value,half_ok,add_exact,sub_exact,a]

def product (a b : Point) : Point :=
  (FixedPoint.mul 64 a.1 b.1 - FixedPoint.mul 64 a.2 b.2,
   FixedPoint.mul 64 a.1 b.2 + FixedPoint.mul 64 a.2 b.1)

theorem product_ok (a b : Point) : value (product a b) = LDL.times 64 (value a) (value b) := by
  apply Complex.ext <;> simp [value,product,LDL.times,sub_exact,add_exact,mul_eq]

def turn : ℕ → Point → Point
  | 0,z => z
  | i+1,z => let t := turn i z; (-t.2,t.1)

theorem turn_ok (i : ℕ) (z : Point) : value (turn i z) = Complex.I^i * value z := by
  induction i with
  | zero => simp [turn]
  | succ i ih =>
    rw [pow_succ',mul_assoc,←ih]
    apply Complex.ext <;> simp [turn,value,decode,neg_div]

def powers (n d : ℕ) : Array Point :=
  let w := primitive d
  ((List.replicate n ()).scanl (fun z _ => product z w) (2^64,0)).toArray

theorem powers_ok (n d i : ℕ) (h : i ≤ n) :
    value ((powers n d)[i]?.getD (0,0)) =
      ConcreteSpectral.power i (ConcreteSpectral.primitive d) := by
  have b : i < (powers n d).size := by simp [powers]; omega
  rw [Array.getElem?_eq_getElem b,Option.getD_some]
  unfold powers at b ⊢
  dsimp only at b ⊢
  rw [List.getElem_toArray,List.getElem_scanl,List.take_replicate,min_eq_left h]
  clear b h
  induction i with
  | zero => apply Complex.ext <;> norm_num [value,ConcreteSpectral.power,decode]
  | succ i ih =>
    rw [List.replicate_succ',List.foldl_append,List.foldl_cons,List.foldl_nil,
      product_ok,ih,primitive_ok,ConcreteSpectral.power]

def entry (n : ℕ) (a : Array Point) (j i : ℕ) :=
  let t := ((2*j+1)*i) % (2*n)
  turn (t/(n/2)) (a[t%(n/2)]?.getD (0,0))

def roots (p : Params) (d : ℕ) :=
  let a := powers p.n d
  fun (j i : Fin p.n) => entry p.n a j.val i.val

theorem roots_ok (d : ℕ) (j i : Fin p.n) :
    value (roots p d j i) = FinitePE.quantizedRoots p d j i := by
  unfold roots entry FinitePE.quantizedRoots
  dsimp only
  rw [turn_ok,powers_ok]
  by_cases h : p.n/2 = 0
  · rw [h,Nat.mod_zero]
    have hn := j.isLt
    have u := Nat.mod_lt ((2*j.val+1)*i.val) (by omega : 0 < 2*p.n)
    omega
  · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h)).le.trans (by omega)

end Tables
end ExpLUTSaved.Uniform
