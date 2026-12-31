import SigabaNeoStd.Lattices.GPU.Trapdoor.Planes
import SigabaNeoStd.Lattices.GPU.Trapdoor.Lifting

/-!
# Signed refinement from the initial image through every carry step

The input to `init_digits_kernel` is the unscaled integer image. We keep
the two residues of each Gram product until `advance_kernel` recovers it.
The row bound controls both the individual products and the recombined
coordinate, including the rounding of a negative quotient.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Planes

open Matrix SigabaNeo.Lattices.Trapdoor.MP12
open scoped Matrix

variable {n m : ℕ}

set_option exponentiation.threshold 400

/-- Mask the bits at offset `lo` in a signed value shifted left by `s`.
A left shift in the middle branch uses only the low 32 input bits. -/
def window (x : ℤ) (s lo bits : ℕ) : ℤ :=
  if lo + bits ≤ s then 0
  else if lo < s then (x % 2^32 * 2^(s-lo)) % 2^bits
  else (x / 2^(lo-s)) % 2^bits

theorem window_eq (x : ℤ) (s lo : ℕ) {bits : ℕ} (hb : bits ≤ 32) :
    window x s lo bits = x * 2^s / 2^lo % 2^bits := by
  have h (hl : lo ≤ s) : x * 2^s / 2^lo = x * 2^(s-lo) := by
    rw [show (2:ℤ)^s = 2^(s-lo) * 2^lo by rw [← pow_add, Nat.sub_add_cancel hl],
      ← mul_assoc, Int.mul_ediv_cancel _ (by positivity)]
  unfold window
  split_ifs with ha hc
  · rw [h (by omega)]
    exact (Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right
      (pow_dvd_pow (2:ℤ) (show bits ≤ s-lo by omega)) _)).symm
  · rw [h hc.le]
    exact (((Int.mod_modEq _ _).of_dvd (pow_dvd_pow _ hb)).mul_right _).eq
  · rw [show (2:ℤ)^lo = 2^s * 2^(lo-s) by rw [← pow_add, Nat.add_sub_of_le (by omega)],
      ← Int.ediv_ediv_of_nonneg (by positivity), Int.mul_ediv_cancel _ (by positivity)]

def initial (v : ZV n) (scale j : ℕ) (i : Fin n) : ℤ :=
  let d := window (v i) (208-scale) (24*j) 24
  if j = 10 ∧ 2^23 ≤ d then d - 2^24 else d

def unpack (a : ℕ → ZV n) (i : Fin n) := planeSum (fun j ↦ a j i)

structure Fits (a : ℕ → ZV n) : Prop where
  plane : ∀ j i, |a j i| ≤ 2^24
  value : ∀ i, |unpack a i| ≤ 2^252

theorem lower_sum (x : ℤ) (width k : ℕ) :
    ∑ j ∈ Finset.range k, x / 2^(width*j) % 2^width * 2^(width*j) =
      x % 2^(width*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, pow_add]
    simp only [Int.emod_def, ← Int.ediv_ediv_of_nonneg (by positivity : (0:ℤ) ≤ 2^(width*k))]
    ring

variable {v : ZV n} {scale : ℕ} {X : Integral m n}

theorem initial_bound (hs : scale ≤ 30) (hv : ∀ i, |v i| ≤ 2^(44+scale)) (i) :
    |v i * 2^(208-scale)| ≤ 2^252 := by
  rw [abs_mul, abs_of_pos (by positivity : (0:ℤ) < 2^(208-scale))]
  refine (mul_le_mul_of_nonneg_right (hv i) (by positivity)).trans_eq ?_
  rw [← pow_add, show 44 + scale + (208-scale) = 252 by omega]

theorem unpack_initial (hs : scale ≤ 30) (hv : ∀ i, |v i| ≤ 2^(44+scale)) (i) :
    unpack (initial v scale) i = v i * 2^(208-scale) := by
  let x := v i * 2^(208-scale)
  have hx : |x| ≤ 2^252 := initial_bound hs hv i
  rw [unpack, planeSum, Finset.sum_range_succ (n := 10)]
  have e : ∑ j ∈ Finset.range 10, x / 2^(24*j) % 2^24 * 2^(24*j) +
      x / 2^(24*10) * 2^(24*10) = x := by
    rw [lower_sum, mul_comm (x / _), Int.emod_add_mul_ediv]
  refine Eq.trans ?_ e
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h : j ≠ 10 := (Finset.mem_range.mp hj).ne
    simp only [initial, h, false_and, ite_false, window_eq _ _ _ (by decide : 24 ≤ 32), x]
  · congr 1
    simp only [initial, window_eq _ _ _ (by decide : 24 ≤ 32), true_and]
    change (if 2^23 ≤ x / 2^240 % 2^24 then x / 2^240 % 2^24 - 2^24
      else x / 2^240 % 2^24) = x / 2^240
    rw [abs_le] at hx
    split <;> omega

theorem fits_initial (hs : scale ≤ 30) (hv : ∀ i, |v i| ≤ 2^(44+scale)) :
    Fits (initial v scale) := by
  constructor
  · intro j i
    simp only [initial, window_eq _ _ _ (by decide : 24 ≤ 32), abs_le]
    split <;> omega
  · intro i
    rw [unpack_initial hs hv]
    exact initial_bound hs hv i

theorem gram_bound (hr : rowBound X ≤ 2^35) {u : ZV n} {M : ℤ} (hm : 0 ≤ M)
    (hu : ∀ i, |u i| ≤ M) (i) : |((Xᵀ * X) *ᵥ u) i| ≤ 2^35 * M := by
  have bound (l : Fin n) : ∑ j, |(Xᵀ * X)ᵀ j l| ≤ (2:ℤ)^35 := by
    have h : ∑ j, ((Xᵀ * X) l j).natAbs ≤ 2^35 :=
      (Finset.le_sup (f := fun i ↦ ∑ j, ((Xᵀ * X) i j).natAbs) (Finset.mem_univ l)).trans hr
    simpa only [Matrix.transpose_apply, Nat.cast_sum, Int.natCast_natAbs, Nat.cast_pow,
      Nat.cast_ofNat] using (Int.ofNat_le.mpr h)
  simpa only [transpose_transpose] using Lifting.transpose_bound _ bound hm hu i

def residues (a : ℕ → ZV n) (j q : ℕ) (i : Fin n) : ℤ := Recovery.residue (a j i) q

theorem residues_eq {a : ℕ → ZV n} (ha : Fits a) (j : ℕ) {q : ℕ}
    (hl : 2^24 < q) (hu : q < 2^31) (i : Fin n) : residues a j q i = a j i % q := by
  have := abs_le.mp (ha.plane j i)
  exact Recovery.residue_eq hu (by omega) (by omega)

/-- The two inputs to the Gram product are the buffers written by `store_digit`. -/
def recovered (X : Integral m n) (a : ℕ → ZV n) (i : Fin n) (j : ℕ) : ℤ :=
  let limb := fun q ↦ Lifting.limb q (((Xᵀ * X) *ᵥ residues a j q) i)
  Recovery.recover (limb Recovery.q) (limb Recovery.aux)

def advance (X : Integral m n) (a : ℕ → ZV n) (j : ℕ) (i : Fin n) :=
  stored (recovered X a i) j

variable {a : ℕ → ZV n}

theorem product_bound (hr : rowBound X ≤ 2^35) (ha : Fits a) (i j) :
    |((Xᵀ * X) *ᵥ a j) i| ≤ 2^59 :=
  (gram_bound hr (by positivity) (ha.plane j) i).trans_eq (by norm_num)

theorem recovered_eq (hr : rowBound X ≤ 2^35) (ha : Fits a) (i) :
    recovered X a i = fun j ↦ ((Xᵀ * X) *ᵥ a j) i := by
  funext j
  have he (q : ℕ) (hl : 2^24 < q) (hu : q < 2^31) :
      ((Xᵀ * X) *ᵥ residues a j q) i % q = ((Xᵀ * X) *ᵥ a j) i % q := by
    have hh (l : Fin n) : residues a j q l % q = a j l % q := by
      rw [residues_eq ha j hl hu, Int.emod_emod_of_dvd _ dvd_rfl]
    simpa only [transpose_transpose] using Lifting.product_emod (Xᵀ * X)ᵀ hh i
  simp only [recovered, Lifting.limb, he Recovery.q (by decide) (by decide),
    he Recovery.aux (by decide) (by decide)]
  exact Recovery.recover_of_le (product_bound hr ha i j)

theorem carry_bound (hr : rowBound X ≤ 2^35) (ha : Fits a) (i j) :
    |acc (recovered X a i) j| ≤ 2^59 + 2^36 ∧ |acc (recovered X a i) j / 2^24| ≤ 2^36 := by
  rw [recovered_eq hr ha]
  exact acc_bound _ (product_bound hr ha i) j

theorem step_bound (hr : rowBound X ≤ 2^35) (ha : Fits a) (i) :
    |((Xᵀ * X) *ᵥ unpack a) i / 2^36| ≤ 2^252 := by
  have h := gram_bound hr (by positivity) ha.value i
  rw [abs_le] at h ⊢
  omega

theorem unpack_advance (hr : rowBound X ≤ 2^35) (ha : Fits a) (i) :
    unpack (advance X a) i = ((Xᵀ * X) *ᵥ unpack a) i / 2^36 := by
  change result (recovered X a i) = _
  rw [recovered_eq hr ha]
  have e := planeSum_mulVec (Xᵀ * X) a (unpack a) (fun _ ↦ rfl) i
  have h := abs_le.mp (step_bound hr ha i)
  rw [result_eq _ (by rw [e]; omega) (by rw [e]; omega), e]

theorem fits_advance (hr : rowBound X ≤ 2^35) (ha : Fits a) : Fits (advance X a) := by
  constructor
  · intro j i
    unfold advance stored word digit
    rw [abs_le]
    split <;> omega
  · intro i
    rw [unpack_advance hr ha]
    exact step_bound hr ha i

def stateWith (product : (ℕ → ZV n) → Fin n → ℕ → ℤ) (scale : ℕ) (v : ZV n) :
    ℕ → ℕ → ZV n
  | 0 => initial v scale
  | k+1 => fun j i ↦ stored (product (stateWith product scale v k) i) j

def state (X : Integral m n) := stateWith (recovered X)

theorem state_zero : state X scale v 0 = initial v scale := rfl

theorem state_succ (k : ℕ) : state X scale v (k+1) = advance X (state X scale v k) := rfl

theorem fits_state (hr : rowBound X ≤ 2^35) (hs : scale ≤ 30)
    (hv : ∀ i, |v i| ≤ 2^(44+scale)) (k : ℕ) : Fits (state X scale v k) := by
  induction k with
  | zero => exact fits_initial hs hv
  | succ k ih => exact fits_advance hr ih

/-- No fit or recovery hypothesis is needed at an intermediate round. -/
theorem iterate_eq (hr : rowBound X ≤ 2^35) (hs : scale ≤ 30)
    (hv : ∀ i, |v i| ≤ 2^(44+scale)) (k : ℕ) (i : Fin n) :
    floorIterates (scaledGram (realM X)) ((1/2^scale : ℝ) • realV v) (2^208) k i =
      (unpack (state X scale v k) i : ℝ) / 2^208 := by
  induction k generalizing i with
  | zero =>
    rw [state_zero, unpack_initial hs hv, floorIterates, Pi.smul_apply, smul_eq_mul, realV]
    push_cast
    have e : (2:ℝ)^208 = 2^(208-scale) * 2^scale := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [e]
    field_simp
  | succ k ih =>
    rw [floorIterates_step _ _ _ _ ih, state_succ, unpack_advance hr (fits_state hr hs hv k)]

end SigabaNeo.Lattices.GPU.Trapdoor.Planes
