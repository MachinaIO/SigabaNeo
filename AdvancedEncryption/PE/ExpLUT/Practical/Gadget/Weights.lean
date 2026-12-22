import PE.ExpLUT.Practical.Gadget.Lifts

/-! Telescoping the exact Gaussian weights. On each CRT lane, position zero
accounts for the lift. It closes the cycle of partial radix sums. -/
namespace AdvancedEncryption.ExpLUT.Practical.Gadget
open PreimageSampling GPV CenterError Compact SpectralSampler LimbMass
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1500000
variable {p : Params}

theorem width_pos (P : Profile p) : 0 < P.gadget.s := by
  rw [P.widthEq]
  have := P.gadgetPos
  positivity

private def root (p : Params) (j : ℕ) := Real.sqrt (normSq p j)

private theorem root_pos (p : Params) (j : ℕ) : 0 < root p j := by
  have h : 0 < normSq p j := by
    rw [normSq, Finset.sum_range_succ']
    simp
  exact Real.sqrt_pos.mpr (by positivity)

private theorem next (p : Params) (j : ℕ) :
    (root p (j+1))^2 = (root p j)^2 + ((p.betaG : ℝ)^(j+1))^2 := by
  simp only [root, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [normSq, Finset.sum_range_succ, normSq, mul_comm 2, pow_mul]
  push_cast
  rfl

private theorem split_weight {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (r w z : ℝ) (h : b^2 = a^2 + w^2) :
    rho s z * rho (s*a) (r-w*z) =
      rho (s*b) r * rho (s*a/b) (z-r*w/b^2) := by
  unfold rho
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  field_simp
  rw [h]
  ring

private def prev {n : ℕ} := (finRotate n).symm

private theorem prev_zero {n : ℕ} {j : Fin n} (hj : j.val = 0) :
    (prev j).val = n-1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero j.pos.ne'
  have e : prev j = Fin.last m := (finRotate _).symm_apply_eq.mpr
    ((Fin.ext hj).trans finRotate_last.symm)
  rw [e]; rfl

private theorem prev_high {n : ℕ} {j : Fin n} (hj : j.val ≠ 0) :
    (prev j).val = j.val-1 := by
  have : NeZero n := j.neZero
  exact coe_finRotate_symm_of_ne_zero (Fin.val_ne_zero_iff.mp hj)

private def part (x : Path p) (i : Tower p) (k : Fin p.n) (j : Place p) :=
  ∑ b : Place p, if b.val ≤ j.val then (p.betaG:ℤ)^b.val*x (i,k,b) else 0

private theorem part_zero (x : Path p) (i : Tower p) (k : Fin p.n) (j : Place p)
    (hj : j.val = 0) : part x i k j = x (i,k,j) := by
  rw [part, Finset.sum_eq_single j]
  · simp [hj]
  · intro b _ hne
    exact ite_eq_right (by intro h; exact hne (Fin.ext (by omega)))
  · simp

private theorem part_last (x : Path p) (i : Tower p) (k : Fin p.n) (j : Place p)
    (hj : j.val = 0) : part x i k (prev j) = radix x i k := by
  unfold part radix
  apply Finset.sum_congr rfl
  intro b _
  exact ite_eq_left (by rw [prev_zero hj]; omega)

private theorem part_step (x : Path p) (i : Tower p) (k : Fin p.n) (j : Place p)
    (hj : j.val ≠ 0) :
    part x i k (prev j) = part x i k j - (p.betaG:ℤ)^j.val*x (i,k,j) := by
  have e : (p.betaG:ℤ)^j.val*x (i,k,j) =
      ∑ b : Place p, if b = j then (p.betaG:ℤ)^b.val*x (i,k,b) else 0 := by simp
  rw [e, part, part, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [prev_high hj]
  by_cases hb : b = j
  · subst b; simp [show ¬j.val ≤ j.val-1 by omega]
  · have hne : b.val ≠ j.val := fun h => hb (Fin.ext h)
    simp [hb, show (b.val ≤ j.val-1) ↔ b.val ≤ j.val by omega]

private theorem residual (h : p.AlgOK) (v : R p) (y : Path p)
    (i : Tower p) (k : Fin p.n) (j : Place p) (hj : j.val ≠ 0) :
    let d := before h y (i,k,j)
    liftValue v d i k - ∑ b : Place p, (p.betaG:ℤ)^b.val * d.a i b k =
      part (complete h v y) i k j := by
  have ht : order p (i,k,first h) < order p (i,k,j) := by
    rw [lane_lt]
    simp [reverseHigh, first, hj, Fin.lt_def]
  have he : liftValue v (before h y (i,k,j)) i k = radix (complete h v y) i k := by
    rw [complete_sum]
    simp only [liftValue, before, state, ht, ↓reduceIte, residue]
  dsimp only
  rw [he, radix, part, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : b.val = 0
  · simp [before, state, hb]
  · have hh : order p (i,k,b) < order p (i,k,j) ↔ j.val < b.val := by
      rw [lane_lt]
      simp only [Fin.lt_def, reverseHigh, hb, hj, ↓reduceDIte]
      omega
    rw [complete_high h v y i k b hb]
    by_cases hbj : b.val ≤ j.val
    · simp [before, state, hb, hbj, hh, not_lt.mpr hbj]
    · simp [before, state, hb, hbj, hh, lt_of_not_ge hbj]

private def potential (s : ℝ) (x : Path p) (i : Tower p) (k : Fin p.n) (j : Place p) :=
  rho (s * root p j.val) (part x i k j)

def numerator (P : Profile p) (v : R p) (y : Path p) (e : Event p) :=
  rho (width P.gadget.s e) ((y e:ℝ) - exactCenter v e (before P.ok y e))

private theorem local_identity (P : Profile p) (v : R p) (y : Path p)
    (i : Tower p) (k : Fin p.n) (j : Place p) :
    let x := complete P.ok v y
    numerator P v y (i,k,j) * potential P.gadget.s x i k j =
    rho P.gadget.s (x (i,k,j)) * potential P.gadget.s x i k (prev j) := by
  dsimp only
  by_cases hj : j.val = 0
  · have he : j = first P.ok := Fin.ext hj
    have hz : root p j.val = 1 := by simp [root,hj,normSq]
    rw [potential, potential, hz, mul_one, part_zero _ _ _ _ hj, part_last _ _ _ _ hj,
      complete_sum, prev_zero hj, mul_comm]
    congr 1
    simp only [numerator, width, exactCenter, hj, ↓reduceIte, root, residue, Int.cast_neg,
      Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [he]
    have hq : (0:ℝ) < p.qPrimes.get i := by exact_mod_cast prime_pos P.ok i
    unfold rho
    congr 2
    field_simp
    ring
  · have h := residual P.ok v y i k j hj
    dsimp only at h
    have hn : (root p j.val)^2 = (root p (j.val-1))^2 + ((p.betaG:ℝ)^j.val)^2 := by
      convert next p (j.val-1) using 2 <;> rw [Nat.sub_add_cancel (by omega : 1 ≤ j.val)]
    have sq : (normSq p j.val:ℝ) = (root p j.val)^2 := (Real.sq_sqrt (by positivity)).symm
    rw [potential, potential, prev_high hj, part_step _ _ _ _ hj, complete_high _ _ _ _ _ _ hj,
      Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, split_weight (width_pos P)
      (root_pos _ _) (root_pos _ _) _ _ _ hn, mul_comm]
    congr 1
    simp only [numerator, width, exactCenter, hj, ↓reduceIte, h, Int.cast_mul,
      Int.cast_pow, Int.cast_natCast, sq]
    rw [Real.sqrt_sq (root_pos p j.val).le]
    rfl

theorem numerator_prod (P : Profile p) (v : R p) (y : Path p) :
    (∏ e, numerator P v y e) = ∏ e, rho P.gadget.s (complete P.ok v y e) := by
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun k _ => ?_
  let f := potential P.gadget.s (complete P.ok v y) i k
  have hn : (∏ j, f j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have ht : (∏ j, f j) ≠ ⊤ := ENNReal.prod_ne_top fun j _ => ENNReal.ofReal_ne_top
  have eq : (∏ j, numerator P v y (i,k,j)) * ∏ j, f j =
      (∏ j, rho P.gadget.s (complete P.ok v y (i,k,j))) * ∏ j, f j := by
    conv_rhs => rw [← prev.prod_comp f]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => local_identity P v y i k j
  exact le_antisymm ((ENNReal.mul_le_mul_iff_left hn ht).mp eq.le)
    ((ENNReal.mul_le_mul_iff_left hn ht).mp eq.ge)

private theorem lane_width (P : Profile p) (i : Tower p) (k : Fin p.n) :
    (∏ j : Place p, width P.gadget.s (i,k,j)) = P.gadget.s^p.digitsPerLimb / p.qPrimes.get i := by
  let r := fun j : Place p => root p j.val
  let q := fun j : Place p => if j = first P.ok then (p.qPrimes.get i:ℝ) else 1
  have hl (j : Place p) :
      width P.gadget.s (i,k,j) * r j * q j = P.gadget.s * r (prev j) := by
    by_cases hj : j.val = 0
    · have hn : (p.qPrimes.get i:ℝ) ≠ 0 := by exact_mod_cast (prime_pos P.ok i).ne'
      have hz : r j = 1 := by simp [r, root, hj, normSq]
      rw [hz, mul_one, show q j = p.qPrimes.get i from ite_eq_left (Fin.ext hj)]
      simp only [width, hj, ↓reduceIte, div_mul_cancel₀ _ hn, r, prev_zero hj, root]
    · have hn := (root_pos p j.val).ne'
      rw [show q j = 1 from ite_eq_right (fun e => hj (congrArg Fin.val e)), mul_one]
      simp only [width, hj, ↓reduceIte, r, prev_high hj]
      exact div_mul_cancel₀ _ hn
  have he := Finset.prod_congr (s₁ := Finset.univ) rfl (fun j _ => hl j)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    prev.prod_comp r, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    show (∏ j, q j) = (p.qPrimes.get i:ℝ) by simp [q], mul_right_comm] at he
  exact (eq_div_iff (show (p.qPrimes.get i:ℝ) ≠ 0 by exact_mod_cast (prime_pos P.ok i).ne')).mpr
    (mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun j _ => (root_pos p j.val).ne')) he)

/-- The product of the prescribed widths is the same scale as the joint limb mass. -/
theorem widths_prod (P : Profile p) :
    (∏ e : Event p, ENNReal.ofReal (width P.gadget.s e)) = scale P := by
  rw [Fintype.prod_prod_type, scale, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => (positive P.gadget (i,k,j)).le), lane_width]
  rfl

end
end AdvancedEncryption.ExpLUT.Practical.Gadget
