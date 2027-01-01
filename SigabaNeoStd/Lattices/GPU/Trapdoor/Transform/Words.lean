import SigabaNeoStd.Lattices.GPU.Trapdoor.Profile.Key

/-!
# Word arithmetic of the fixed CUDA transform

The functions below restate, over `ℕ` with explicit reductions modulo `2^32` and `2^64`,
the word arithmetic of `SigabaNeoStd/Lattices/GPU/Trapdoor/cuda/transforms.cuh` and of
`power` and `roots_kernel` in `operations.cuh`. Each reduction is one truncation of the
C code, so the theorems state that the wrapping computation returns the canonical
residue. The scheduling of the transform, its permutations and the ring isomorphism are
proved elsewhere.

The last section fixes the two moduli of `mp12.cuh`, their roots and their scalings.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Transform

/-! ## The Shoup constant -/

/-- `uint64_t((static_cast<unsigned __int128>(w) << 64) / p)` of `roots_kernel`. -/
def shoup64 (w p : ℕ) : ℕ := w * 2 ^ 64 / p % 2 ^ 64

/-- `raw_ntt_shoup<uint32_t>`, that is `static_cast<uint32_t>(shoup >> 32)`. -/
def shoupWord (s : ℕ) : ℕ := s / 2 ^ 32 % 2 ^ 32

theorem shoup64_eq {w p : ℕ} (h : w < p) : shoup64 w p = w * 2 ^ 64 / p := by
  have hp : 0 < p := by omega
  refine Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hp).mpr ?_)
  rw [Nat.mul_comm]
  exact Nat.mul_lt_mul_of_pos_left h (by norm_num)

/-- The high word of the 64-bit constant is the 32-bit constant `⌊w 2^32 / p⌋`. -/
theorem shoupWord_shoup64 {w p : ℕ} (h : w < p) :
    shoupWord (shoup64 w p) = w * 2 ^ 32 / p := by
  have hp : 0 < p := by omega
  have e : w * 2 ^ 64 / p / 2 ^ 32 = w * 2 ^ 32 / p := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm p, ← Nat.div_div_eq_div_mul,
      show w * 2 ^ 64 = w * 2 ^ 32 * 2 ^ 32 by ring, Nat.mul_div_cancel _ (by norm_num)]
  rw [shoupWord, shoup64_eq h, e]
  refine Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hp).mpr ?_)
  rw [Nat.mul_comm]
  exact Nat.mul_lt_mul_of_pos_left h (by norm_num)

theorem shoupWord_lt (s : ℕ) : shoupWord s < 2 ^ 32 := Nat.mod_lt _ (by norm_num)

/-! ## Addition and subtraction -/

/-- `raw_ntt_add` on `uint32_t`. -/
def addWord (a b p : ℕ) : ℕ :=
  let s := (a + b) % 2 ^ 32
  if p ≤ s then (s + 2 ^ 32 - p) % 2 ^ 32 else s

/-- `raw_ntt_sub` on `uint32_t`. The sum `a + modulus` is itself a 32-bit word. -/
def subWord (a b p : ℕ) : ℕ :=
  if b ≤ a then (a + 2 ^ 32 - b) % 2 ^ 32 else ((a + p) % 2 ^ 32 + 2 ^ 32 - b) % 2 ^ 32

theorem addWord_eq {a b p : ℕ} (hp : p < 2 ^ 31) (ha : a < p) (hb : b < p) :
    addWord a b p = (a + b) % p := by
  have h1 : (a + b) % 2 ^ 32 = a + b := Nat.mod_eq_of_lt (by omega)
  simp only [addWord, h1]
  split_ifs with h
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (a := a + b - p) (by omega)]
    omega
  · exact (Nat.mod_eq_of_lt (by omega)).symm

theorem subWord_eq {a b p : ℕ} (hp : p < 2 ^ 31) (ha : a < p) (hb : b < p) :
    subWord a b p = (a + p - b) % p := by
  unfold subWord
  split_ifs with h
  · rw [show a + p - b = a - b + p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (a := a - b) (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (a := a + p - b) (by omega)]
    omega

theorem addWord_lt {a b p : ℕ} (hp : p < 2 ^ 31) (ha : a < p) (hb : b < p) :
    addWord a b p < p := by
  rw [addWord_eq hp ha hb]
  exact Nat.mod_lt _ (by omega)

theorem subWord_lt {a b p : ℕ} (hp : p < 2 ^ 31) (ha : a < p) (hb : b < p) :
    subWord a b p < p := by
  rw [subWord_eq hp ha hb]
  exact Nat.mod_lt _ (by omega)

theorem addWord_cast {a b p : ℕ} (hp : p < 2 ^ 31) (ha : a < p) (hb : b < p) :
    ((addWord a b p : ℕ) : ZMod p) = a + b := by
  rw [addWord_eq hp ha hb, ZMod.natCast_mod, Nat.cast_add]

theorem subWord_cast {a b p : ℕ} (hp : p < 2 ^ 31) (ha : a < p) (hb : b < p) :
    ((subWord a b p : ℕ) : ZMod p) = a - b := by
  rw [subWord_eq hp ha hb, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add,
    ZMod.natCast_self, add_zero]

/-! ## The Shoup product -/

/-- `__umulhi`, the high word of a product of two 32-bit words. -/
def umulhi (a b : ℕ) : ℕ := a * b / 2 ^ 32 % 2 ^ 32

/-- `raw_ntt_mul` on `uint32_t`, with its two wrapping products, its wrapping difference
and its conditional subtraction. `s` is the 32-bit Shoup constant of `m`. -/
def mulWord (v m s p : ℕ) : ℕ :=
  let r := (v * m % 2 ^ 32 + 2 ^ 32 - umulhi v s * p % 2 ^ 32) % 2 ^ 32
  if p ≤ r then (r + 2 ^ 32 - p) % 2 ^ 32 else r

/-- The 32-bit branch of `mul_mod_shoup_u64`. It truncates the value and the multiplier
to their low words and the 64-bit Shoup constant to its high word. -/
def mulShoup64 (v m s p : ℕ) : ℕ :=
  mulWord (v % 2 ^ 32) (m % 2 ^ 32) (shoupWord s) (p % 2 ^ 32)

theorem umulhi_eq {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    umulhi a b = a * b / 2 ^ 32 := by
  refine Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by norm_num)).mpr ?_)
  calc a * b ≤ a * 2 ^ 32 := Nat.mul_le_mul_left _ hb.le
    _ < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right ha (by norm_num)

/-- The unreduced Shoup remainder lies in `[0, 2p)`. Only `m` has to be canonical. -/
theorem shoup_remainder {v m p : ℕ} (hp : 0 < p) (hv : v < 2 ^ 32) :
    v * (m * 2 ^ 32 / p) / 2 ^ 32 * p ≤ v * m ∧
      v * m < v * (m * 2 ^ 32 / p) / 2 ^ 32 * p + 2 * p := by
  set s := m * 2 ^ 32 / p with hs
  set Q := v * s / 2 ^ 32 with hQ
  have he := Nat.div_add_mod (m * 2 ^ 32) p
  have he' := Nat.mod_lt (m * 2 ^ 32) hp
  have hf := Nat.div_add_mod (v * s) (2 ^ 32)
  have hf' := Nat.mod_lt (v * s) (show 0 < 2 ^ 32 by norm_num)
  rw [← hs] at he
  rw [← hQ] at hf
  set e := m * 2 ^ 32 % p
  set f := v * s % 2 ^ 32
  have key : v * m * 2 ^ 32 = Q * p * 2 ^ 32 + f * p + v * e := by
    have h1 : v * m * 2 ^ 32 = v * (p * s + e) := by rw [he]; ring
    have h2 : v * s = 2 ^ 32 * Q + f := hf.symm
    calc v * m * 2 ^ 32 = v * s * p + v * e := by rw [h1]; ring
      _ = (2 ^ 32 * Q + f) * p + v * e := by rw [h2]
      _ = Q * p * 2 ^ 32 + f * p + v * e := by ring
  have b1 : f * p ≤ 2 ^ 32 * p := Nat.mul_le_mul_right _ hf'.le
  have b2 : v * e < 2 ^ 32 * p := by
    calc v * e ≤ v * p := Nat.mul_le_mul_left _ he'.le
      _ < 2 ^ 32 * p := Nat.mul_lt_mul_of_pos_right hv hp
  constructor
  · have : Q * p * 2 ^ 32 ≤ v * m * 2 ^ 32 := by omega
    exact Nat.le_of_mul_le_mul_right this (by norm_num)
  · have : v * m * 2 ^ 32 < (Q * p + 2 * p) * 2 ^ 32 := by
      have : (Q * p + 2 * p) * 2 ^ 32 = Q * p * 2 ^ 32 + 2 ^ 32 * p + 2 ^ 32 * p := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right this

/-- The wrapping Shoup product returns the canonical product. The value may be any
32-bit word. The multiplier is canonical and `s` is its 32-bit Shoup constant. -/
theorem mulWord_eq {v m p : ℕ} (hp1 : 1 < p) (hp : p < 2 ^ 31) (hv : v < 2 ^ 32)
    (hm : m < p) : mulWord v m (m * 2 ^ 32 / p) p = v * m % p := by
  have hp0 : 0 < p := by omega
  have hs : m * 2 ^ 32 / p < 2 ^ 32 := by
    refine (Nat.div_lt_iff_lt_mul hp0).mpr ?_
    rw [Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left hm (by norm_num)
  obtain ⟨h1, h2⟩ := shoup_remainder (m := m) hp0 hv
  simp only [mulWord, umulhi_eq hv hs]
  generalize v * (m * 2 ^ 32 / p) / 2 ^ 32 = Q at h1 h2 ⊢
  have hX : v * m % p = (v * m - Q * p) % p := by
    conv_lhs => rw [show v * m = v * m - Q * p + Q * p by omega]
    exact Nat.add_mul_mod_self_right _ _ _
  rw [hX]
  generalize v * m = X at h1 h2 ⊢
  generalize Q * p = Y at h1 h2 ⊢
  have hr : (X % 2 ^ 32 + 2 ^ 32 - Y % 2 ^ 32) % 2 ^ 32 = X - Y := by omega
  rw [hr]
  split_ifs with h
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (a := X - Y - p) (by omega)]
    omega
  · exact (Nat.mod_eq_of_lt (by omega)).symm

theorem mulWord_lt {v m p : ℕ} (hp1 : 1 < p) (hp : p < 2 ^ 31) (hv : v < 2 ^ 32)
    (hm : m < p) : mulWord v m (m * 2 ^ 32 / p) p < p := by
  rw [mulWord_eq hp1 hp hv hm]
  exact Nat.mod_lt _ (by omega)

/-- The butterfly product with the staged constant `raw_ntt_shoup(shoup[i])`. -/
theorem mulWord_shoup64 {v m p : ℕ} (hp1 : 1 < p) (hp : p < 2 ^ 31) (hv : v < 2 ^ 32)
    (hm : m < p) : mulWord v m (shoupWord (shoup64 m p)) p = v * m % p := by
  rw [shoupWord_shoup64 hm, mulWord_eq hp1 hp hv hm]

/-- The 32-bit branch of `mul_mod_shoup_u64` on the table entries of `roots_kernel`.
Its guard is `modulus < 2^31 && value <= UINT32_MAX`. -/
theorem mulShoup64_eq {v m p : ℕ} (hp1 : 1 < p) (hp : p < 2 ^ 31) (hv : v < 2 ^ 32)
    (hm : m < p) : mulShoup64 v m (shoup64 m p) p = v * m % p := by
  rw [mulShoup64, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (a := m) (by omega),
    Nat.mod_eq_of_lt (a := p) (by omega), mulWord_shoup64 hp1 hp hv hm]

theorem mulWord_cast {v m p : ℕ} (hp1 : 1 < p) (hp : p < 2 ^ 31) (hv : v < 2 ^ 32)
    (hm : m < p) : ((mulWord v m (shoupWord (shoup64 m p)) p : ℕ) : ZMod p) = v * m := by
  rw [mulWord_shoup64 hp1 hp hv hm, ZMod.natCast_mod, Nat.cast_mul]

/-! ## Square and multiply -/

/-- The loop of `power<P>` on its two `uint64_t` registers. The products wrap modulo
`2^64` before the reduction. The first argument bounds the number of iterations. -/
def powerLoop (P : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, t, _, _ => t
  | n + 1, t, s, k =>
    if k = 0 then t
    else powerLoop P n (if k % 2 = 1 then t * s % 2 ^ 64 % P else t) (s * s % 2 ^ 64 % P) (k / 2)

/-- `power<P>(a, k)` with its final truncation to `uint32_t`. -/
def power (P a k : ℕ) : ℕ := powerLoop P 32 1 a k % 2 ^ 32

theorem powerLoop_spec {P : ℕ} (hP0 : 0 < P) (hP : P < 2 ^ 32) :
    ∀ (n t s k : ℕ), t < 2 ^ 32 → s < 2 ^ 32 → k < 2 ^ n →
      powerLoop P n t s k % P = t * s ^ k % P ∧ (t < P → powerLoop P n t s k < P) := by
  intro n
  induction n with
  | zero =>
    intro t s k _ _ hk
    have : k = 0 := by omega
    subst this
    simp [powerLoop]
  | succ n ih =>
    intro t s k ht hs hk
    rw [powerLoop]
    split_ifs with h0 h1
    · subst h0
      simp
    · have hts : t * s % 2 ^ 64 = t * s := Nat.mod_eq_of_lt (by nlinarith)
      have hss : s * s % 2 ^ 64 = s * s := Nat.mod_eq_of_lt (by nlinarith)
      have hlt : ∀ x, x % P < 2 ^ 32 := fun x => (Nat.mod_lt x hP0).trans hP
      obtain ⟨e, l⟩ := ih (t * s % 2 ^ 64 % P) (s * s % 2 ^ 64 % P) (k / 2) (hlt _) (hlt _)
        (by omega)
      refine ⟨?_, fun _ => l (Nat.mod_lt _ hP0)⟩
      rw [e, hts, hss]
      conv_rhs => rw [← Nat.div_add_mod k 2, h1, pow_succ, pow_mul]
      rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod,
        ← sq]
      ring_nf
    · have hss : s * s % 2 ^ 64 = s * s := Nat.mod_eq_of_lt (by nlinarith)
      have hlt : ∀ x, x % P < 2 ^ 32 := fun x => (Nat.mod_lt x hP0).trans hP
      obtain ⟨e, l⟩ := ih t (s * s % 2 ^ 64 % P) (k / 2) ht (hlt _) (by omega)
      refine ⟨?_, l⟩
      rw [e, hss]
      have hk2 : k % 2 = 0 := by omega
      conv_rhs => rw [← Nat.div_add_mod k 2, hk2, add_zero, pow_mul]
      rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← sq]

/-- `power<P>` returns the canonical power for every 32-bit base and exponent. -/
theorem power_eq {P a k : ℕ} (hP1 : 1 < P) (hP : P < 2 ^ 32) (ha : a < 2 ^ 32)
    (hk : k < 2 ^ 32) : power P a k = a ^ k % P := by
  obtain ⟨e, l⟩ := powerLoop_spec (by omega) hP 32 1 a k (by norm_num) ha hk
  have hl := l hP1
  rw [power, Nat.mod_eq_of_lt (hl.trans hP), ← Nat.mod_eq_of_lt hl, e, one_mul]

theorem power_lt {P a k : ℕ} (hP1 : 1 < P) (hP : P < 2 ^ 32) (ha : a < 2 ^ 32)
    (hk : k < 2 ^ 32) : power P a k < P := by
  rw [power_eq hP1 hP ha hk]
  exact Nat.mod_lt _ (by omega)

theorem power_cast {P a k : ℕ} (hP1 : 1 < P) (hP : P < 2 ^ 32) (ha : a < 2 ^ 32)
    (hk : k < 2 ^ 32) : ((power P a k : ℕ) : ZMod P) = (a : ZMod P) ^ k := by
  rw [power_eq hP1 hP ha hk, ZMod.natCast_mod, Nat.cast_pow]

/-! ## The inverse table -/

/-- The inverse table of `roots_kernel` uses the exponent `2N - i`. -/
theorem inverse_pow {R : Type*} [CommRing R] {ψ : R} {N i : ℕ} (h : ψ ^ N = -1)
    (hi : i ≤ 2 * N) : ψ ^ (2 * N - i) * ψ ^ i = 1 := by
  rw [← pow_add, Nat.sub_add_cancel hi, Nat.mul_comm, pow_mul, h]
  norm_num

/-- Entry `i` of the inverse table is the inverse of entry `i` of the forward table. -/
theorem power_inverse {P a N i : ℕ} (hP1 : 1 < P) (hP : P < 2 ^ 32) (ha : a < 2 ^ 32)
    (hN : 2 * N < 2 ^ 32) (h : (a : ZMod P) ^ N = -1) (hi : i ≤ 2 * N) :
    ((power P a (2 * N - i) : ℕ) : ZMod P) * (power P a i : ℕ) = 1 := by
  rw [power_cast hP1 hP ha (by omega), power_cast hP1 hP ha (by omega), inverse_pow h hi]

/-! ## The two moduli of `mp12.cuh` -/

open SigabaNeo.Lattices.Trapdoor.MP12

/-- Lucas certificate with the generator 13. Here `aux - 1 = 2^26 * 3^3`. -/
theorem prime_aux : Nat.Prime 1811939329 := by
  refine lucas_primality _ 13 (by reduce_mod_char) ?_
  intro p hp hd
  have hd' : p ∣ 2 ^ 26 * 3 ^ 3 := by simpa using hd
  have hp' : p = 2 ∨ p = 3 := by
    rcases (Nat.Prime.dvd_mul hp).mp hd' with h | h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    · exact .inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))
  rcases hp' with rfl | rfl
  · rw [show (1811939329 - 1) / 2 = 905969664 by norm_num]
    reduce_mod_char
    decide
  · rw [show (1811939329 - 1) / 3 = 603979776 by norm_num]
    reduce_mod_char
    decide

scoped instance : Fact (Nat.Prime 1811939329) := ⟨prime_aux⟩

/-- The base of the auxiliary tables is a root of `X^1024 + 1`. -/
theorem aux_root_pow : (1154101769 : ZMod 1811939329) ^ 1024 = -1 := by
  reduce_mod_char

/-- `root.inv` of the `q` limb is the inverse of the degree. -/
theorem q_scale : (1024 : ZMod 2013265921) * 2011299841 = 1 := by
  reduce_mod_char

/-- `root.inv` of the auxiliary limb is the inverse of the degree. -/
theorem aux_scale : (1024 : ZMod 1811939329) * 1810169857 = 1 := by
  reduce_mod_char

/-- The forward `q` table holds the powers of the root. -/
theorem q_power {i : ℕ} (hi : i < 2 ^ 32) :
    ((power 2013265921 1340477990 i : ℕ) : ZMod 2013265921) = 1340477990 ^ i := by
  rw [power_cast (by norm_num) (by norm_num) (by norm_num) hi]
  norm_num

/-- The forward auxiliary table holds the powers of the root. -/
theorem aux_power {i : ℕ} (hi : i < 2 ^ 32) :
    ((power 1811939329 1154101769 i : ℕ) : ZMod 1811939329) = 1154101769 ^ i := by
  rw [power_cast (by norm_num) (by norm_num) (by norm_num) hi]
  norm_num

/-- The inverse `q` table holds the inverses of the forward entries. -/
theorem q_power_inverse {i : ℕ} (hi : i ≤ 2048) :
    ((power 2013265921 1340477990 (2 * 1024 - i) : ℕ) : ZMod 2013265921) *
      (power 2013265921 1340477990 i : ℕ) = 1 :=
  power_inverse (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [Nat.cast_ofNat]; exact Profile.root_pow) hi

/-- The inverse auxiliary table holds the inverses of the forward entries. -/
theorem aux_power_inverse {i : ℕ} (hi : i ≤ 2048) :
    ((power 1811939329 1154101769 (2 * 1024 - i) : ℕ) : ZMod 1811939329) *
      (power 1811939329 1154101769 i : ℕ) = 1 :=
  power_inverse (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [Nat.cast_ofNat]; exact aux_root_pow) hi

/-- Both moduli meet the bound of the 32-bit word path. -/
theorem q_lt : 2013265921 < 2 ^ 31 := by norm_num

theorem aux_lt : 1811939329 < 2 ^ 31 := by norm_num

end SigabaNeo.Lattices.GPU.Trapdoor.Transform
