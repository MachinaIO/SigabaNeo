import SigabaNeoStd.Lattices.Trapdoor.MP12.Regularity

/-!
# Statistical TrapGen for a ring row

The public row has one uniformly random left block, shared by all gadget columns.
The secret is sampled in the coefficient domain. Neither the statistical bound nor
key generation uses a spectral test or conditions on a factorization succeeding.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open SigabaNeo.Lattices.NTT (Split)

open Cslib Cslib.Probability
open scoped ENNReal Cslib.Probability.PMF

variable {N m w q d : ℕ} [Fact q.Prime] [NeZero d]

def short (η : ℕ) (x : Fin (2 * η + 1)) : ℤ := x.val - (η : ℤ)

theorem short_bound (η : ℕ) (x : Fin (2 * η + 1)) : |short η x| ≤ η := by
  rw [abs_le]
  unfold short
  omega

theorem short_injective {η : ℕ} (h : 2 * η < q) :
    Function.Injective (fun x ↦ (short η x : ZMod q)) := by
  intro x y he
  simp only [short, Int.cast_sub, Int.cast_natCast, sub_left_inj] at he
  have he' := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at he'
  exact Fin.ext he'

abbrev Left (N m q : ℕ) := Fin m → Negacyclic (ZMod q) N
abbrev Row (N m w q : ℕ) := Fin m ⊕ Fin w → Negacyclic (ZMod q) N
abbrev Trap (N m w : ℕ) := Columns (Negacyclic ℤ N) m w

def decode (η : ℕ) (x : Fin w → Code N m (2 * η + 1)) : Trap N m w :=
  fun j i ↦ .ofCoeffs fun k ↦ short η (x j i k)

def trapGen (η : ℕ) (g : Fin w → Negacyclic (ZMod q) N) (a : Left N m q)
    (x : Fin w → Code N m (2 * η + 1)) : Row N m w q × Trap N m w :=
  let t := decode η x
  (publicRow a g (residues q t), t)

noncomputable def gen (m η : ℕ) (g : Fin w → Negacyclic (ZMod q) N) :
    PMF (Row N m w q × Trap N m w) :=
  (PMF.uniformOfFintype (Left N m q)).bind fun a ↦
    (PMF.uniformOfFintype (Fin w → Code N m (2 * η + 1))).map (trapGen η g a)

noncomputable def genError (N m w q d : ℕ) : ℝ :=
  w * (Real.sqrt ((1 + ((q : ℝ) - 1) / d ^ m) ^ N - 1) / 2)

private theorem average_dist {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (p : PMF α) (f : α → PMF β) {B : ℝ}
    (hh : Fintype.card β * (∑ a, (p a).toReal * PMF.collisionProbability (f a)) ≤ B) :
    ∑ a, (p a).toReal * dist (f a) (PMF.uniformOfFintype β) ≤ Real.sqrt (B - 1) / 2 := by
  let u := PMF.uniformOfFintype β
  let k (a : α) := (Fintype.card β : ℝ) * PMF.collisionProbability (f a) - 1
  have hk (a) : 4 * dist (f a) u ^ 2 ≤ k a := PMF.dist_uniform_sq_le (f a)
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), Finset.sum_mul]
  apply Real.le_sqrt_of_sq_le
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
    (f := fun a ↦ (p a).toReal) (g := fun a ↦ (p a).toReal * k a)
    (r := fun a ↦ (p a).toReal * dist (f a) u * 2)
    (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (le_trans (by positivity) (hk a)))
    (fun a _ ↦ by
      have e := mul_le_mul_of_nonneg_left (hk a) (sq_nonneg (p a).toReal)
      nlinarith only [e])
  rw [PMF.sum_toReal, one_mul] at hc
  refine hc.trans ?_
  simp only [k, mul_sub, mul_one, Finset.sum_sub_distrib, PMF.sum_toReal]
  refine sub_le_sub ?_ le_rfl
  simpa only [Finset.mul_sum, mul_left_comm] using hh

private theorem dist_slots (r : Split N q) {code : Fin d → ZMod q}
    (hc : Function.Injective code) (m w : ℕ) :
    dist ((PMF.uniformOfFintype (Seed N m q)).bind fun a ↦
      (PMF.pi fun _ : Fin w ↦
        (PMF.uniformOfFintype (Code N m d)).map (hash r code a)).map (a, ·))
      ((PMF.uniformOfFintype (Seed N m q)).bind fun a ↦
        (PMF.pi fun _ : Fin w ↦ PMF.uniformOfFintype (Fin N → ZMod q)).map (a, ·)) ≤
      genError N m w q d := by
  refine (PMF.dist_bind_pair_pi_le_sum _ _ _).trans ?_
  simp only [PMF.dist_bind_pair, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, genError]
  refine mul_le_mul_of_nonneg_left (average_dist _ _ ?_) (by positivity)
  simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
    using mean_collision_le r hc m

noncomputable def seedEquiv (r : Split N q) (m : ℕ) : Left N m q ≃ Seed N m q :=
  (Equiv.piCongrRight fun _ ↦ r.equiv).trans (Equiv.piComm _)

private noncomputable def publish (r : Split N q) (m : ℕ) (g : Fin w → Negacyclic (ZMod q) N) :
    (Seed N m q × (Fin w → Fin N → ZMod q)) ≃ Row N m w q :=
  (Equiv.prodCongr (seedEquiv r m).symm
    (Equiv.piCongrRight fun j ↦ r.equiv.symm.trans (Equiv.subLeft (g j)))).trans
      (Equiv.sumArrowEquivProdArrow _ _ _).symm

variable [NeZero N]

private theorem publish_hash (r : Split N q) (η : ℕ) (g : Fin w → Negacyclic (ZMod q) N)
    (a : Left N m q) (x : Fin w → Code N m (2 * η + 1)) :
    publish r m g (seedEquiv r m a,
      fun j ↦ hash r (fun b ↦ (short η b : ZMod q)) (seedEquiv r m a) (x j)) =
    (trapGen η g a x).1 := by
  funext k
  cases k with
  | inl i => exact congrFun ((seedEquiv r m).symm_apply_apply a) i
  | inr j =>
    change g j - r.equiv.symm _ = g j - ∑ i, a i * residues q (decode η x) j i
    congr 1
    apply r.equiv.symm_apply_eq.mpr
    funext k
    change (∑ i, r.eval (residues q (decode η x) j i) k * r.eval (a i) k) =
      r.eval (∑ i, a i * residues q (decode η x) j i) k
    rw [r.eval_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [r.eval_mul, mul_comm]

/-- The marginal law of *all* public columns. The trapdoor remains secret. -/
theorem closeTo_gen (r : Split N q) (m : ℕ) {η : ℕ} (h : 2 * η < q)
    (g : Fin w → Negacyclic (ZMod q) N) :
    CloseTo ((gen m η g).map Prod.fst) (PMF.uniformOfFintype (Row N m w q))
      (ENNReal.ofReal (genError N m w q (2 * η + 1))) := by
  have hc := (closeTo_of_dist (dist_slots r (short_injective h) m w)).map (publish r m g)
  rw [PMF.map_bind] at hc
  simp only [PMF.pi_map, PMF.pi_uniformOfFintype, PMF.map_comp, PMF.uniformOfFintype_prod,
    PMF.uniformOfFintype_map_equiv] at hc
  rw [← PMF.uniformOfFintype_map_equiv (seedEquiv r m), PMF.bind_map] at hc
  unfold gen
  rw [PMF.map_bind]
  convert hc using 1
  congr 1
  funext a
  rw [PMF.map_comp]
  exact congrArg (fun f ↦ (PMF.uniformOfFintype _).map f) (funext fun x ↦
    (publish_hash r η g a x).symm)

omit [Fact q.Prime] [NeZero d] in
/-- An explicit form of the regularity error when `N (q-1) / d^m` is small. -/
theorem genError_le (hq : 1 ≤ q) (hd : 0 < d) {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (h : 2 * N * ((q : ℝ) - 1) ≤ c ^ 2 * (d : ℝ) ^ m) :
    genError N m w q d ≤ w * (c / 2) := by
  unfold genError
  have hD : (0 : ℝ) < (d : ℝ) ^ m := by positivity
  have hq' : (0 : ℝ) ≤ (q : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hq)
  set x := ((q : ℝ) - 1) / (d : ℝ) ^ m with hx
  have hx0 : 0 ≤ x := div_nonneg hq' hD.le
  have hy : 2 * (N * x) ≤ c ^ 2 := by
    rw [hx, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hD]
    linarith
  have hc2 : c ^ 2 ≤ 1 := pow_le_one₀ hc hc1
  have hP : (1 + x) ^ N - 1 ≤ c ^ 2 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simpa using sq_nonneg c
    have hx1 : x ≤ 1 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    have hb : 1 + (N : ℝ) * (-x) ≤ (1 + -x) ^ N := one_add_mul_le_pow (by linarith) N
    have hP0 : (0 : ℝ) ≤ (1 + x) ^ N := by positivity
    have hm : (1 + x) ^ N * (1 + -x) ^ N ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    have h1 : (1 + x) ^ N * (1 - N * x) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith) hP0).trans hm
    nlinarith
  gcongr
  exact Real.sqrt_le_iff.mpr ⟨hc, hP⟩

end SigabaNeo.Lattices.Trapdoor.MP12
