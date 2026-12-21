import PE.ExpLUT.Practical.Schedule

/-! Balanced radix digits and the tower-major CRT gadget in Compact. -/
namespace AdvancedEncryption.ExpLUT.Practical.Compact

noncomputable section

def carry (b : ℕ) (x : ℤ) := (x - step b x) / b

theorem step_bound {b : ℕ} (hb : 0 < b) (x : ℤ) :
    |step b x| ≤ (b : ℤ) / 2 := by
  have h := Int.emod_nonneg x (show (b : ℤ) ≠ 0 by omega)
  have h' := Int.emod_lt_of_pos x (show (0 : ℤ) < b by omega)
  unfold step
  dsimp only
  rw [abs_le]
  split <;> omega

theorem digit_bound (p : Params) (h : 0 < p.betaG) (j : ℕ) (v : R p) (i : Fin p.n) :
    |digit p j v i| ≤ (p.betaG : ℤ) / 2 := step_bound h _

theorem carry_eq (b : ℕ) (x : ℤ) : step b x + b * carry b x = x := by
  have hd : (b : ℤ) ∣ x - step b x := by
    have hx := Int.emod_add_mul_ediv x b
    unfold step
    dsimp only
    split
    · exact ⟨x / b + 1, by linarith⟩
    · exact ⟨x / b, by linarith⟩
  rw [carry, Int.mul_ediv_cancel' hd]
  ring

private theorem last_carry {b : ℕ} (hb : 0 < b) (x : ℤ)
    (h : 2 * |x| ≤ (b : ℤ)) : carry b x = 0 := by
  have h0 : 0 < (b : ℤ) := by omega
  have h1 := Int.emod_add_mul_ediv x b
  have ha := le_abs_self x
  have hl := neg_le_abs x
  by_cases hx : 0 ≤ x
  · have a := Int.ediv_eq_zero_of_lt hx (show x < (b:ℤ) by omega)
    have e : x % (b:ℤ) = x := by rw [a] at h1; linarith
    simp [carry, step, e, a, show ¬ (b:ℤ) < 2*x by omega]
  · have a : x / (b : ℤ) = -1 := by
      have a' := Int.add_mul_ediv_left (x+b) (-1) h0.ne'
      rw [Int.ediv_eq_zero_of_lt (show 0 ≤ x + (b:ℤ) by omega) (by omega),
        show x + (b:ℤ) + b * (-1) = x by ring] at a'
      simpa using a'
    have e : x % (b:ℤ) = x + b := by rw [a] at h1; linarith
    have k : step b x = x := by
      unfold step
      dsimp only
      rw [a, e]
      split <;> omega
    simp [carry,k]

/-- At an exact half, the final quotient is zero by ties-to-even. -/
theorem reconstruct_integer {b : ℕ} (hb : 0 < b) (he : Even b) (d : ℕ) (x : ℤ)
    (h : 2 * |x| ≤ (b : ℤ)^d) :
    ∑ i : Fin d, (b:ℤ)^i.val * step b ((carry b)^[i.val] x) = x := by
  induction d generalizing x with
  | zero => have := le_abs_self x; have := neg_le_abs x; simp at h ⊢; omega
  | succ d ih =>
    have h0 : (0 : ℤ) < b := by omega
    have bound : 2 * |carry b x| ≤ (b : ℤ)^d := by
      by_cases hd : d = 0
      · simp [hd] at h
        simp [last_carry hb x h]
      by_contra! hbad
      have hdiv : Even ((b : ℤ)^d) := (Even.pow_of_ne_zero (by exact_mod_cast he : Even (b : ℤ)) hd)
      obtain ⟨t, ht⟩ := hdiv
      have hm : (b : ℤ)^d + 2 ≤ 2 * |carry b x| := by omega
      have hs := step_bound hb x
      have eq := carry_eq b x
      rw [pow_succ] at h
      have hi : (b : ℤ) * |carry b x| ≤ |x| + |step b x| := by
        rw [← abs_of_pos h0, ← abs_mul, show (b:ℤ) * carry b x = x - step b x by linarith]
        exact abs_sub _ _
      have hs2 : 2 * |step b x| ≤ (b:ℤ) := by omega
      nlinarith [mul_le_mul_of_nonneg_left hm h0.le]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Function.iterate_zero_apply, Fin.val_succ,
      Function.iterate_succ_apply, pow_succ', mul_assoc, ← Finset.mul_sum, ih _ bound, carry_eq]

variable {p : Params}

private theorem prime_coprime {l : ℕ} (hl : Nat.Prime l) (L : List ℕ) (h : l ∉ L)
    (hp : ∀ m ∈ L, Nat.Prime m) : Nat.Coprime l L.prod := by
  induction L with
  | nil => simp
  | cons m t ih =>
    simp only [List.mem_cons, not_or] at h
    exact ((Nat.coprime_primes hl (hp m (by simp))).mpr h.1).mul_right
      (ih h.2 fun y hy ↦ hp y (by simp [hy]))

private theorem factors_dvd (a : ℕ) (L : List ℕ) (h : L.Nodup)
    (hp : ∀ m ∈ L, Nat.Prime m) (hd : ∀ m ∈ L, m ∣ a) : L.prod ∣ a := by
  induction L with
  | nil => simp
  | cons m t ih =>
    obtain ⟨hm, ht⟩ := List.nodup_cons.mp h
    have hp' : ∀ y ∈ t, Nat.Prime y := fun y hy ↦ hp y (by simp [hy])
    exact (prime_coprime (hp m (by simp)) t hm hp').mul_dvd_of_dvd_of_dvd
      (hd m (by simp)) (ih ht hp' fun y hy ↦ hd y (by simp [hy]))

private theorem primes (h : p.BasisOK) {l : ℕ} (hl : l ∈ p.qPrimes) : Nat.Prime l :=
  (h.2.2.2.2.2.2 l (List.mem_append_left _ hl)).1

private theorem sufficient (h : p.BasisOK) (hb : 0 < p.baseBits)
    (hg : p.betaG = 2 ^ p.baseBits) {l : ℕ} (hl : l ∈ p.qPrimes) :
    l < p.betaG ^ p.digitsPerLimb := by
  have he := (h.2.2.2.2.2.2 l (List.mem_append_left _ hl)).2.1
  rw [hg, ← pow_mul]
  refine he.trans_le (pow_le_pow_right₀ (by decide) ?_)
  unfold Params.digitsPerLimb
  have hd := Nat.mod_add_div (p.crtBits + p.baseBits - 1) p.baseBits
  have hm := Nat.mod_lt (p.crtBits + p.baseBits - 1) hb
  omega

/-- Exact per-prime integer reconstruction before reducing the digits. -/
theorem reconstruct_limb (h : p.BasisOK) (hb : 0 < p.baseBits)
    (hg : p.betaG = 2 ^ p.baseBits) {l : ℕ} (hl : l ∈ p.qPrimes) (v : ZMod l) :
    ∑ i : Fin p.digitsPerLimb, (p.betaG:ℤ)^i.val *
      step p.betaG ((carry p.betaG)^[i.val] v.valMinAbs) = v.valMinAbs := by
  let _ : NeZero l := ⟨(primes h hl).ne_zero⟩
  apply reconstruct_integer
  · rw [hg]; positivity
  · rw [hg]; exact (even_two.pow_of_ne_zero hb.ne')
  · have hm := v.natAbs_valMinAbs_le
    rw [← Int.natCast_natAbs]
    exact_mod_cast (show 2 * v.valMinAbs.natAbs ≤ p.betaG ^ p.digitsPerLimb from
      (show 2 * v.valMinAbs.natAbs ≤ l by omega).trans (sufficient h hb hg hl).le)

/-- Tower-major offset in the compact gadget. -/
def position (p : Params) (i : Fin p.qPrimes.length) (d : Fin p.digitsPerLimb) :=
  d.val + p.digitsPerLimb * i.val

private theorem index_div (i : Fin p.qPrimes.length) (d : Fin p.digitsPerLimb) :
    position p i d / p.digitsPerLimb = i.val := by
  unfold position
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt d.isLt), Nat.div_eq_of_lt d.isLt, zero_add]

private theorem index_mod (i : Fin p.qPrimes.length) (d : Fin p.digitsPerLimb) :
    position p i d % p.digitsPerLimb = d.val := by
  unfold position
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]

def idempotent (p : Params) (l : ℕ) : ZMod p.q :=
  let c := p.q / l
  (c : ZMod p.q) * (((c : ZMod l)⁻¹).val : ZMod p.q)

theorem weight_eq (i : Fin p.qPrimes.length) (d : Fin p.digitsPerLimb) :
    (crtWeight p (position p i d) : ZMod p.q) =
      idempotent p (p.qPrimes.get i) * (p.betaG:ZMod p.q)^d.val := by
  unfold crtWeight
  dsimp only
  rw [index_div, index_mod, List.getElem?_eq_getElem i.isLt, ZMod.natCast_mod]
  simp only [Option.getD_some, Nat.cast_mul, Nat.cast_pow]
  rfl

theorem reconstruct_tower (h : p.BasisOK) (hb : 0 < p.baseBits)
    (hg : p.betaG = 2 ^ p.baseBits) (i : Fin p.qPrimes.length) (v : R p) (j : Fin p.n) :
    ∑ d : Fin p.digitsPerLimb, (crtWeight p (position p i d) : ZMod p.q) *
      dec p (position p i d) v j = idempotent p (p.qPrimes.get i) *
      (((v j).val : ZMod (p.qPrimes.get i)).valMinAbs : ZMod p.q) := by
  have hi := reconstruct_limb h hb hg (p.qPrimes.get_mem i)
    ((v j).val : ZMod (p.qPrimes.get i))
  rw [← hi, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [weight_eq, mul_assoc, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  unfold dec digit
  dsimp only
  rw [index_div, index_mod, List.getElem?_eq_getElem i.isLt]
  rfl

private theorem cofactor (h : p.BasisOK) {l : ℕ} (hl : l ∈ p.qPrimes) :
    p.q / l = (p.qPrimes.erase l).prod := by
  rw [Params.q, ← List.prod_erase hl, Nat.mul_div_cancel_left _ (primes h hl).pos]

/-- Each CRT idempotent projects to the corresponding Kronecker delta. -/
theorem project (h : p.BasisOK) {l m : ℕ} (hl : l ∈ p.qPrimes) (hm : m ∈ p.qPrimes) :
    ZMod.castHom (show l ∣ p.q from List.dvd_prod hl) (ZMod l) (idempotent p m) =
      if l = m then 1 else 0 := by
  have hn := h.2.2.1.of_append_left
  unfold idempotent
  dsimp only
  rw [map_mul, map_natCast, map_natCast, cofactor h hm]
  split
  · rename_i he
    subst m
    let _ : NeZero l := ⟨(primes h hl).ne_zero⟩
    rw [ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr
      (prime_coprime (primes h hl) _ hn.not_mem_erase fun _ hy ↦
        primes h (List.mem_of_mem_erase hy)).symm)
  · rename_i he
    rw [(ZMod.natCast_eq_zero_iff _ l).mpr
      (List.dvd_prod ((List.mem_erase_of_ne he).mpr hl)), zero_mul]

private theorem ext_crt (h : p.BasisOK) {x y : ZMod p.q}
    (he : ∀ i : Fin p.qPrimes.length,
      ZMod.castHom (show p.qPrimes.get i ∣ p.q from List.dvd_prod (p.qPrimes.get_mem i))
        (ZMod (p.qPrimes.get i)) x =
      ZMod.castHom (show p.qPrimes.get i ∣ p.q from List.dvd_prod (p.qPrimes.get_mem i))
        (ZMod (p.qPrimes.get i)) y) : x = y := by
  apply sub_eq_zero.mp
  rw [← ZMod.coe_valMinAbs (x-y), ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
  apply factors_dvd _ _ h.2.2.1.of_append_left (fun _ hi ↦ primes h hi)
  intro l hl
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hl
  rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let F := ZMod.castHom (show p.qPrimes.get i ∣ p.q from
    List.dvd_prod (p.qPrimes.get_mem i)) (ZMod (p.qPrimes.get i))
  rw [← map_intCast F, ZMod.coe_valMinAbs, map_sub, sub_eq_zero]
  exact he i

theorem reconstruct_crt (h : p.BasisOK) (hb : 0 < p.baseBits)
    (hg : p.betaG = 2 ^ p.baseBits) (v : R p) (j : Fin p.n) :
    ∑ i : Fin p.qPrimes.length, ∑ d : Fin p.digitsPerLimb,
      (crtWeight p (position p i d) : ZMod p.q) * dec p (position p i d) v j = v j := by
  simp_rw [reconstruct_tower h hb hg]
  apply ext_crt h
  intro i
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_mul, project h (p.qPrimes.get_mem i) (p.qPrimes.get_mem i), ite_eq_left rfl,
      one_mul, map_intCast, ZMod.coe_valMinAbs]
    have hq : 0 < p.q := by
      apply List.prod_pos
      exact fun _ hl ↦ (primes h hl).pos
    let _ : NeZero p.q := ⟨hq.ne'⟩
    rw [← ZMod.natCast_zmod_val (v j), map_natCast, ZMod.natCast_zmod_val]
  · intro k _ hk
    rw [map_mul, project h (p.qPrimes.get_mem i) (p.qPrimes.get_mem k),
      ite_eq_right (fun e ↦ hk (h.2.2.1.of_append_left.get_inj_iff.mp e.symm)), zero_mul]
  · simp

/-- The flat gadget product used by the scheme, in the same tower-major
order as the CUDA decomposition. -/
theorem reconstruct_flat (h : p.AlgOK) (v : R p) :
    ∑ j : Fin p.tau, (crtWeight p j : ZMod p.q) • dec p j v = v := by
  obtain ⟨_, hp, hb, _, hg, ht, _⟩ := h
  let e : Fin p.qPrimes.length × Fin p.digitsPerLimb ≃ Fin p.tau :=
    finProdFinEquiv.trans (finCongr ht.symm)
  rw [← e.sum_comp, Fintype.sum_prod_type]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact reconstruct_crt hp hb hg v j

end
end AdvancedEncryption.ExpLUT.Practical.Compact
