import PE.ExpLUT.Practical.Decompress

/-! Appendix B, Lemma 12. A column is arbitrary, so there is no dependence
on the number of input columns. Work with integer lifts, reducing only
the published coefficients. Each gadget entry is a constant polynomial. -/

namespace AdvancedEncryption.ExpLUT.Practical.Dc
open Cslib

abbrev Vec (n : ℕ) := Fin n → ℤ

variable {n p q : ℕ}

def row (s a b : Vec n) : Vec n := negacyclicMul s a + b

private theorem row_split (s a b x y : Vec n) (g p : ℤ) (i : Fin n) :
    g * row s (a - p • x) (b - p • y) i =
    row s (g • a) (g • b) i - p * row s (g • x) (g • y) i := by
  simp only [row, negacyclicMul_sub, negacyclicMul_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem rot_bound {s : Vec n} {B : ℤ} (hs : ∀ j, |s j| ≤ B) (i j : Fin n) :
    |rotMatrix s i j| ≤ B := by
  simp only [rotMatrix, Matrix.of_apply]
  split
  · apply hs
  · rw [abs_neg]; apply hs

private theorem row_bound {s a b : Vec n} {B : ℤ}
    (hs : ∀ j, |s j| ≤ B) (ha : ∀ j, 2 * |a j| ≤ (p : ℤ))
    (hb : ∀ j, 2 * |b j| ≤ (p : ℤ)) (i : Fin n) :
    2 * |row s a b i| ≤ n * B * p + p := by
  have h : 2 * |negacyclicMul s a i| ≤ n * B * p := by
    change 2 * |∑ j, rotMatrix s i j * a j| ≤ _
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by decide : (0:ℤ) ≤ 2)).trans ?_
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _j : Fin n, B * p := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, mul_left_comm]
        exact mul_le_mul (rot_bound hs i j) (ha j) (by positivity)
          ((abs_nonneg _).trans (hs j))
      _ = _ := by simp [mul_assoc]
  unfold row
  rw [Pi.add_apply]
  linarith only [h, hb i, abs_add_le (negacyclicMul s a i) (b i)]

section
variable (rounding : ℤ → ℤ)

/-- Integer lift of one decompressed gadget column. -/
def expand (g : ℤ) (v : Vec n) : Vec n := fun i ↦ rounding (g * v i)

private theorem bound_lift (hr : ∀ z, 2 * |z - (p:ℤ) * rounding z| < (p:ℤ))
    (s a b x y e : Vec n) (g B E : ℤ) (hg : |g| ≤ (q:ℤ))
    (hs : ∀ i, |s i| ≤ B) (he : ∀ i, |e i| ≤ E) (i : Fin n) :
    let z := row s (a - (p:ℤ) • x) (b - (p:ℤ) • y) i + e i
    let u := row s (expand rounding g a - (g • x)) (expand rounding g b - (g • y)) i
    2 * (p:ℤ) * |rounding (g*z) - u| ≤ 2*q*E + n*B*p + 2*p := by
  intro z u
  let err (v : Vec n) := g • v - (p:ℤ) • expand rounding g v
  have res (v : Vec n) (j : Fin n) : 2 * |err v j| ≤ (p:ℤ) := (hr (g*v j)).le
  have h := row_bound hs (res a) (res b) i
  have eq : (p:ℤ) * (rounding (g*z) - u) =
      row s (err a) (err b) i + g * e i - (g*z - p * rounding (g*z)) := by
    rw [show g*z = g * row s (a - (p:ℤ) • x) (b - (p:ℤ) • y) i + g * e i
      from mul_add _ _ _, row_split]
    simp only [u, err, row, negacyclicMul_sub, negacyclicMul_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hge : |g * e i| ≤ (q:ℤ)*E := by
    rw [abs_mul]
    exact mul_le_mul hg (he i) (abs_nonneg _) (by positivity)
  have ha := abs_add_le (row s (err a) (err b) i) (g*e i)
  have hb := abs_sub (row s (err a) (err b) i + g*e i) (g*z-p*rounding (g*z))
  rw [mul_assoc, ← abs_of_nonneg (Int.natCast_nonneg p), ← abs_mul, eq, abs_of_nonneg (Int.natCast_nonneg p)]
  linarith only [ha, hb, h, hge, hr (g*z), abs_of_nonneg (Int.natCast_nonneg p)]
end


def reduce (m : ℕ) (v : Vec n) : Poly n m := fun i ↦ v i

theorem reduce_row (m : ℕ) (s a b : Vec n) :
    reduce m (row s a b) = negacyclicMul (reduce m s) (reduce m a) + reduce m b := by
  funext i
  simp only [reduce, row, Pi.add_apply, negacyclicMul, Matrix.mulVec, dotProduct,
    Int.cast_add, Int.cast_sum, Int.cast_mul, rotMatrix, Matrix.of_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

def weight (P : Params) (d : ℕ) := (crtWeight P d : ZMod P.q).valMinAbs

theorem odd_aux (P : Params) (h : P.BasisOK) (d : ℕ) (hd : d ∈ P.pPrimes) : Odd d := by
  have eq := (h.2.2.2.2.2.2 d (List.mem_append_right _ hd)).2.2
  rw [Nat.odd_iff, ← Nat.mod_mod_of_dvd d (dvd_mul_right 2 P.n), eq]

theorem odd_product (P : Params) (h : P.BasisOK) : Odd P.p := by
  have all := odd_aux P h
  unfold Params.p
  generalize P.pPrimes = L at all ⊢
  induction L with
  | nil => simp
  | cons d ds ih =>
    rw [List.prod_cons]
    exact (all d (by simp)).mul (ih fun a ha ↦ all a (by simp [ha]))

/-- Each retained limb of the CUDA loop agrees with the projection of
the full compact polynomial. The prime hypotheses follow from BasisOK. -/
theorem kernel_compact (P : Params) (h : P.BasisOK) (v : Compact.Big P)
    (d : ℕ) (i : Fin P.n) (l : ℕ) (hl : l ∈ P.qPrimes) :
    P.pPrimes.reverse.foldl drop
      (fun m ↦ ((v i).val : ZMod m) * weight P d) l =
      ZMod.castHom (show l ∣ P.q from List.dvd_prod hl) (ZMod l) (Compact.dc P v d i) := by
  have prime (a : ℕ) (ha : a ∈ P.pPrimes) :=
    (h.2.2.2.2.2.2 a (List.mem_append_right _ ha)).1
  have prime' (a : ℕ) (ha : a ∈ P.qPrimes) :=
    (h.2.2.2.2.2.2 a (List.mem_append_left _ ha)).1
  have hQ : 0 < P.Q := mul_pos (odd_product P h).pos
    (List.prod_pos fun a ha ↦ (prime' a ha).pos)
  let _ : NeZero P.Q := ⟨hQ.ne'⟩
  obtain ⟨_, nd, disj⟩ := List.nodup_append.mp h.2.2.1
  have pair : P.pPrimes.Pairwise Nat.Coprime :=
    List.Pairwise.imp_of_mem (fun ha hb hne ↦
      (Nat.coprime_primes (prime _ ha) (prime _ hb)).mpr hne) nd
  have cop (a : ℕ) (ha : a ∈ P.pPrimes) : Nat.Coprime a l :=
    (Nat.coprime_primes (prime _ ha) (prime' _ hl)).mpr (disj l hl a ha).symm
  have kt := kernel_eq P.pPrimes (odd_aux P h) pair (v i).val (weight P d) l cop
  simp only [Int.cast_natCast] at kt
  rw [kt, compact_lift P (odd_product P h) hQ v d i (v i).val (by simp)]
  unfold dc
  rw [map_intCast, mul_comm (↑(v i).val : ℤ)]
  rfl

theorem expand_eq (P : Params) (hp : Odd P.p) (hQ : 0 < P.Q) (v : Vec P.n) (d : ℕ) :
    reduce P.q (expand (nearest P.p) (weight P d) v) =
      Compact.dc P (reduce P.Q v) d := by
  funext i
  exact (compact_lift P hp hQ _ d i (v i) rfl).symm

/-- Appendix B.1, Lemma 12 at every input column and every gadget index.
The hypothesis is the compact encoding equation modulo Q. The output is the
same equation modulo q after expanding that column by the centered CRT
weight. The integer inequality multiplies the manuscript bound by 2p. -/
theorem encoding_decompression (P : Params) (hp : Odd P.p) (hQ : 0 < P.Q)
    (s a b x y e : Vec P.n) (c : Compact.Big P) (B E : ℤ)
    (hs : ∀ i, |s i| ≤ B) (he : ∀ i, |e i| ≤ E)
    (enc : c = reduce P.Q
      (row s (a - (P.p:ℤ) • x) (b - (P.p:ℤ) • y) + e)) (d : ℕ) :
    ∃ e' : Vec P.n,
      Compact.dc P c d =
        negacyclicMul (reduce P.q s)
          (Compact.dc P (reduce P.Q a) d - reduce P.q (weight P d • x)) +
        (Compact.dc P (reduce P.Q b) d - reduce P.q (weight P d • y)) +
          reduce P.q e' ∧
      ∀ i, 2 * (P.p:ℤ) * |e' i| ≤ 2*P.q*E + P.n*B*P.p + 2*P.p := by
  let g := weight P d
  let z := row s (a - (P.p:ℤ) • x) (b - (P.p:ℤ) • y) + e
  let r := expand (n := P.n) (nearest P.p) g
  let u := row s (r a - g • x) (r b - g • y)
  refine ⟨r z - u, ?_, ?_⟩
  · have sub (v w : Vec P.n) : reduce P.q (v-w) = reduce P.q v - reduce P.q w := by
      funext i
      simp [reduce]
    rw [enc, ← expand_eq P hp hQ, ← expand_eq P hp hQ, ← expand_eq P hp hQ,
      ← sub, ← sub, ← reduce_row, sub]
    change reduce P.q (r z) = reduce P.q u + (reduce P.q (r z) - reduce P.q u)
    abel
  · have hq : 0 < P.q := Nat.pos_of_ne_zero fun h ↦ by simp [Params.Q, h] at hQ
    let _ : NeZero P.q := ⟨hq.ne'⟩
    have hg : |g| ≤ (P.q : ℤ) := by
      have hh : g.natAbs ≤ P.q / 2 := ZMod.natAbs_valMinAbs_le _
      rw [← Int.natCast_natAbs]
      omega
    exact bound_lift (nearest P.p) (nearest_bound hp) s a b x y e g B E hg hs he

/-- The same bound with the input relation stated directly over R_Q.
Here a and b are the two published rows at the chosen column. -/
theorem lemma12 (P : Params) (basis : P.BasisOK)
    (s x y e : Vec P.n) (a b c : Compact.Big P) (B E : ℤ)
    (hs : ∀ i, |s i| ≤ B) (he : ∀ i, |e i| ≤ E)
    (enc : c = negacyclicMul (reduce P.Q s) (a - (P.p : ZMod P.Q) • reduce P.Q x) +
      (b - (P.p : ZMod P.Q) • reduce P.Q y) + reduce P.Q e) (d : ℕ) :
    ∃ e' : Vec P.n,
      Compact.dc P c d = negacyclicMul (reduce P.q s)
        (Compact.dc P a d - (crtWeight P d : ZMod P.q) • reduce P.q x) +
        (Compact.dc P b d - (crtWeight P d : ZMod P.q) • reduce P.q y) + reduce P.q e' ∧
      ∀ i, 2 * (P.p:ℤ) * |e' i| ≤ 2*P.q*E + P.n*B*P.p + 2*P.p := by
  have hp := odd_product P basis
  have hQ : 0 < P.Q := mul_pos hp.pos (List.prod_pos fun l hl ↦
    (basis.2.2.2.2.2.2 l (List.mem_append_left _ hl)).1.pos)
  let lift (v : Compact.Big P) : Vec P.n := fun i ↦ (v i).valMinAbs
  have back (v : Compact.Big P) : reduce P.Q (lift v) = v := by
    funext i
    exact ZMod.coe_valMinAbs _
  have shift (v : Compact.Big P) (w : Vec P.n) :
      reduce P.Q (lift v - (P.p:ℤ) • w) = v - (P.p : ZMod P.Q) • reduce P.Q w := by
    funext i
    simp [reduce, lift, ZMod.coe_valMinAbs]
  have input : c = reduce P.Q
      (row s (lift a - (P.p:ℤ) • x) (lift b - (P.p:ℤ) • y) + e) := by
    have add (u : Vec P.n) : reduce P.Q (u+e) = reduce P.Q u + reduce P.Q e := by
      funext i
      simp [reduce]
    rw [add, reduce_row, shift, shift, enc]
  have scale (v : Vec P.n) :
      reduce P.q (weight P d • v) = (crtWeight P d : ZMod P.q) • reduce P.q v := by
    funext i
    simp [reduce, weight, ZMod.coe_valMinAbs]
  simpa only [back, scale] using
    encoding_decompression P hp hQ s (lift a) (lift b) x y e c B E hs he input d

end AdvancedEncryption.ExpLUT.Practical.Dc
