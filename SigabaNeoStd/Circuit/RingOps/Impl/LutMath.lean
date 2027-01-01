import SigabaNeoStd.Circuit.RingOps.Component

/-!
# A closed form of the LUT coefficients

The coefficient `t` of `lutc N K b c j = W⁻¹ Σ_{i<W} c_i σ_{g^j}(X^{2N − i})` (`W = 2^b`,
`W⁻¹ = 2^{K − b}`) when every `c_i = a_i X^{e_i}` is a signed monomial with a scalar factor:

* `aut_monoX_pow_gen`: `σ_k(X^q) = X^{k (q mod N) + N ⌊q/N⌋}` for every `k` (no oddness needed);
* `coeffs_smul_monoX_pow`: the coefficient `t` of `a X^v` is `a` if `v ≡ t`, `−a` if
  `v ≡ t + N` (mod `2N`), and `0` otherwise (`ind`);
* `coeffs_lutc`: the coefficient `t` of `lutc` is `2^{K − b} Σ_i a_i ind(v_i, t)` with
  `v_i = e_i + k (q mod N) + N ⌊q/N⌋`, `q = 2N − i`, `k = g^j`;
* `lutV_mod`: `v_i mod 2N` is `(e_i + k (2N − i) + N [k even ∧ 0 < i ≤ N]) mod 2N`, the form the
  machine computes (`vM`), with `k (2N − i) mod 2N` built incrementally.

For mode `0` (`c_i = X^{L_i}`): `a_i = 1`, `e_i = L_i`; for mode `1` (`c_i = L_i`): `a_i = L_i`,
`e_i = 0` (`lutA`, `lutE`, `coeffs_lutCoefs`).
-/

namespace SigabaNeo.Circuit.RingOps.LutMath

open SigabaNeo SigabaNeo.Lattices Cslib Finset

/-- `σ_k(X^q) = X^{k (q mod N) + N ⌊q / N⌋}`, for every `k`. -/
theorem aut_monoX_pow_gen {R : Type*} [CommRing R] (N k q : ℕ) :
    aut N k ((monoX N : Negacyclic R N) ^ q) = monoX N ^ (k * (q % N) + N * (q / N)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hn
  · exact Negacyclic.eq_of_zero _ _
  rw [monoX_pow_eq q, aut_smul, aut_monoX_pow_of_lt k (Nat.mod_lt q hn), pow_add,
    pow_mul (monoX N : Negacyclic R N) N, monoX_pow_n, Algebra.smul_def, mul_comm]
  simp

/-- The signed indicator of `v ≡ t` (`+1`) or `v ≡ t + N` (`−1`) modulo `2N`. -/
def ind {R : Type*} [Ring R] (N v t : ℕ) : R :=
  (if v % (2 * N) = t then 1 else 0) - (if v % (2 * N) = t + N then 1 else 0)

theorem coeffs_smul_monoX_pow {R : Type*} [CommRing R] (N : ℕ) (a : R) (v : ℕ) (t : Fin N) :
    (a • (monoX N : Negacyclic R N) ^ v).coeffs t = a * ind N v t := by
  rw [Negacyclic.coeffs_smul, monoX_pow, coeffs_mono]
  simp [monoCoeffs, ind]

/-- The exponent of term `i` of `lutc` at `k = g^j`. -/
def lutV (N W j i e : ℕ) : ℕ :=
  e + gGen N W ^ j * ((2 * N - i) % N) + N * ((2 * N - i) / N)

/-- **The coefficients of `lutc`** for terms `c_i = a_i X^{e_i}`. -/
theorem coeffs_lutc {N K b : ℕ} (c : ℕ → SigabaNeo.Circuit.RingOps.RR N K) (a : ℕ → ZMod (SigabaNeo.Circuit.RingOps.modQ K)) (e : ℕ → ℕ)
    (hc : ∀ i, c i = a i • (monoX N : SigabaNeo.Circuit.RingOps.RR N K) ^ e i) (j : ℕ) (t : Fin N) :
    (SigabaNeo.Circuit.RingOps.lutc N K b c j).coeffs t = (2 : ZMod (SigabaNeo.Circuit.RingOps.modQ K)) ^ (K - b) *
      ∑ i ∈ range (2 ^ b), a i * ind N (lutV N (2 ^ b) j i (e i)) t := by
  unfold SigabaNeo.Circuit.RingOps.lutc
  rw [← Algebra.smul_def, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
    Negacyclic.coeffs_sum, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc, SigabaNeo.Circuit.RingOps.sigmaE, aut_monoX_pow_gen, smul_mul_assoc, ← pow_add, coeffs_smul_monoX_pow,
    lutV, add_assoc]

/-- The scalar factor of term `i`. -/
def lutA (K md x : ℕ) : ZMod (SigabaNeo.Circuit.RingOps.modQ K) := if md = 0 then 1 else (x : ZMod (SigabaNeo.Circuit.RingOps.modQ K))

/-- The monomial exponent of term `i`. -/
def lutE (md x : ℕ) : ℕ := if md = 0 then x else 0

theorem term_eq (N K md x : ℕ) :
    (if md = 0 then (monoX N : SigabaNeo.Circuit.RingOps.RR N K) ^ x else ((x : ℕ) : SigabaNeo.Circuit.RingOps.RR N K)) =
      lutA K md x • (monoX N : SigabaNeo.Circuit.RingOps.RR N K) ^ lutE md x := by
  unfold lutA lutE
  split_ifs
  · simp
  · rw [pow_zero, ← Algebra.algebraMap_eq_smul_one, map_natCast]

/-- **The coefficients of the Component `LutCoefs`.** -/
theorem coeffs_lutCoefs (N K b md : ℕ) (L : List ℕ) (j : ℕ) (t : Fin N) :
    (if md = 0 then SigabaNeo.Circuit.RingOps.lutc N K b (fun i => (monoX N : SigabaNeo.Circuit.RingOps.RR N K) ^ L.getD i 0) j
      else SigabaNeo.Circuit.RingOps.lutc N K b (fun i => ((L.getD i 0 : ℕ) : SigabaNeo.Circuit.RingOps.RR N K)) j).coeffs t =
      (2 : ZMod (SigabaNeo.Circuit.RingOps.modQ K)) ^ (K - b) * ∑ i ∈ range (2 ^ b),
        lutA K md (L.getD i 0) * ind N (lutV N (2 ^ b) j i (lutE md (L.getD i 0))) t := by
  have h := coeffs_lutc (b := b) (fun i => if md = 0 then (monoX N : SigabaNeo.Circuit.RingOps.RR N K) ^ L.getD i 0
    else ((L.getD i 0 : ℕ) : SigabaNeo.Circuit.RingOps.RR N K)) (fun i => lutA K md (L.getD i 0))
    (fun i => lutE md (L.getD i 0)) (fun i => term_eq N K md _) j t
  rw [← h]
  split_ifs <;> rfl

/-! ### The exponent modulo `2N` in the machine's form -/

/-- `k (2N − i) mod 2N` with `k = g^j`. -/
def oM (N W j i : ℕ) : ℕ := gGen N W ^ j * (2 * N - i) % (2 * N)

/-- The sign correction: `k` even and `0 < i ≤ N`. -/
def flagM (N W j i : ℕ) : Bool := decide (gGen N W ^ j % 2 = 0 ∧ 0 < i ∧ i ≤ N)

/-- The exponent modulo `2N` as the machine computes it. -/
def vM (N W j i e : ℕ) : ℕ :=
  ((e % (2 * N) + oM N W j i) % (2 * N) + (if flagM N W j i then N else 0)) % (2 * N)

theorem cast_mul_N_eq (N k : ℕ) :
    ((k * N : ℕ) : ZMod (2 * N)) = ((k % 2 * N : ℕ) : ZMod (2 * N)) := by
  conv_lhs => rw [← Nat.mod_add_div k 2]
  have h : ((2 * N : ℕ) : ZMod (2 * N)) = 0 := ZMod.natCast_self _
  push_cast
  rw [add_mul, mul_comm (2 : ZMod (2 * N)), mul_assoc, mul_comm (2 : ZMod (2 * N)) _]
  push_cast at h
  rw [show ((k / 2 : ℕ) : ZMod (2 * N)) * ((N : ZMod (2 * N)) * 2) =
    ((k / 2 : ℕ) : ZMod (2 * N)) * (2 * (N : ZMod (2 * N))) by ring, h]
  ring

theorem lutV_mod (N W j i e : ℕ) (hN : 0 < N) : lutV N W j i e % (2 * N) = vM N W j i e := by
  unfold vM lutV oM flagM
  set k := gGen N W ^ j
  rw [← ZMod.natCast_eq_natCast_iff']
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ite, Nat.cast_zero, ZMod.natCast_mod]
  have h2 : ((2 * N : ℕ) : ZMod (2 * N)) = 0 := ZMod.natCast_self _
  have hk := cast_mul_N_eq N k
  push_cast at h2 hk ⊢
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [Nat.sub_zero, Nat.mul_mod_left, show 2 * N / N = 2 by
      rw [Nat.mul_div_assoc _ (dvd_refl N), Nat.div_self hN]]
    simp only [lt_self_iff_false, false_and, and_false, decide_false,
      Bool.false_eq_true, ite_false]
    push_cast
    rw [show (N : ZMod (2 * N)) * 2 = 2 * N by ring, h2]
  rcases Nat.lt_or_ge N i with hNi | hiN
  · -- `N < i`
    have hf : ¬ (k % 2 = 0 ∧ 0 < i ∧ i ≤ N) := by omega
    simp only [hf, decide_false, Bool.false_eq_true, ite_false]
    rcases Nat.lt_or_ge i (2 * N) with hi2 | hi2
    · rw [Nat.mod_eq_of_lt (by omega : 2 * N - i < N), Nat.div_eq_of_lt (by omega : 2 * N - i < N)]
      push_cast; ring
    · rw [show 2 * N - i = 0 by omega]; simp
  · -- `0 < i ≤ N`
    have hq1 : (2 * N - i) % N = N - i := by
      rw [show 2 * N - i = (N - i) + N * 1 by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    have hq2 : (2 * N - i) / N = 1 := by
      rw [show 2 * N - i = (N - i) + N * 1 by omega, Nat.add_mul_div_left _ _ hN,
        Nat.div_eq_of_lt (by omega)]
    rw [hq1, hq2, show 2 * N - i = (N - i) + N by omega]
    push_cast
    rw [Nat.cast_sub (by omega : i ≤ N)]
    have e1 : (k : ZMod (2 * N)) * ((N : ZMod (2 * N)) - i + N) =
        k * ((N : ZMod (2 * N)) - i) + k * N := by ring
    rw [e1, hk]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · simp only [h, true_and, show 0 < i ∧ i ≤ N from ⟨hi, hiN⟩, decide_true, ite_true]
      push_cast; ring
    · simp only [h, show ¬ (1 = 0) from by omega, false_and, decide_false, Bool.false_eq_true,
        ite_false]
      push_cast; ring

end SigabaNeo.Circuit.RingOps.LutMath
