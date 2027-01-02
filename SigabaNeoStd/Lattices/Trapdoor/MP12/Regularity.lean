import SigabaNeoStd.Lattices.Trapdoor.MP12.Basic
import SigabaNeoStd.Lattices.NTT.Split
import SigabaNeoStd.Lattices.Gaussian.Smooth
import SigabaNeoStd.Lattices.LeftoverHash
import CslibFrontier.Probability.Collision

/-!
# A leftover hash bound for split negacyclic rings

This is the residue-degree-one case of Boudgoust and Lapiha, Corollary 4
(2025/1080). An input column consists of independent uniform coefficient codes.
The proof only requires that the code alphabet injects into the residue field.
In particular it does not require differences of short polynomials to be units.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open SigabaNeo.Lattices.NTT (Split)

open Cslib Cslib.Probability
open scoped Matrix Cslib.Probability.PMF
noncomputable section

variable {N m q d : ℕ} [Fact q.Prime] [NeZero d]

abbrev Code (N m d : ℕ) := Fin m → Fin N → Fin d
abbrev Seed (N m q : ℕ) := Fin N → Fin m → ZMod q

/-- The evaluations for a single column of short polynomials. -/
def slots (r : Split N q) (code : Fin d → ZMod q) (x : Code N m d)
    (j : Fin N) (i : Fin m) : ZMod q :=
  r.eval (.ofCoeffs fun k ↦ code (x i k)) j

def hash (r : Split N q) (code : Fin d → ZMod q) (a : Seed N m q) (x : Code N m d)
    (j : Fin N) : ZMod q :=
  slots r code x j ⬝ᵥ a j

private def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  ∑ x, f x / Fintype.card α

private theorem avg_const {α : Type} [Fintype α] [Nonempty α] (a : ℝ) :
    avg (fun _ : α ↦ a) = a := by
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card α : ℝ) ≠ 0 := by positivity
  field_simp

private theorem avg_comm {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    avg (fun x ↦ avg (f x)) = avg (fun y ↦ avg fun x ↦ f x y) := by
  simp only [avg, Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ div_right_comm _ _ _

private theorem avg_sum {α β : Type} [Fintype α] (s : Finset β) (f : α → β → ℝ) :
    avg (fun x ↦ ∑ i ∈ s, f x i) = ∑ i ∈ s, avg (fun x ↦ f x i) := by
  simp only [avg, Finset.sum_div]
  rw [Finset.sum_comm]

private theorem avg_mul {α : Type} [Fintype α] (b : ℝ) (f : α → ℝ) :
    avg (fun i ↦ b * f i) = b * avg f := by
  simp only [avg, Finset.mul_sum, mul_div_assoc]

private theorem avg_mono {α : Type} [Fintype α] {f g : α → ℝ} (h : ∀ i, f i ≤ g i) :
    avg f ≤ avg g :=
  Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right (h i) (by positivity)

private theorem avg_pmf {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∑ a, (PMF.uniformOfFintype α a).toReal * f a = avg f := by
  simp only [avg, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    div_eq_mul_inv, mul_comm]

private theorem avg_pi {α : Type} [Fintype α] (f : Fin N → α → ℝ) :
    avg (fun x : Fin N → α ↦ ∏ j, f j (x j)) = ∏ j, avg (f j) := by
  simp only [avg, ← Finset.sum_div, ← Fintype.prod_sum f, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

omit [NeZero d] in
/-- Inject the codewords in the fiber into their remaining `N-|s|` coefficients. -/
theorem fiber_card_le (r : Split N q) {code : Fin d → ZMod q} (hc : Function.Injective code)
    (s : Finset (Fin N)) (x : Code N m d) :
    (Finset.univ.filter fun y : Code N m d ↦
      ∀ j ∈ s, slots r code x j = slots r code y j).card ≤ (d ^ (N - s.card)) ^ m := by
  have hs : s.card ≤ N := by simpa using s.card_le_univ
  let tail (y : Code N m d) (i : Fin m) (k : Fin (N - s.card)) :=
    y i ⟨s.card + k.val, by omega⟩
  have card : (d ^ (N - s.card)) ^ m = (Finset.univ :
      Finset (Fin m → Fin (N - s.card) → Fin d)).card := by simp
  rw [card]
  refine Finset.card_le_card_of_injOn tail (fun _ _ ↦ Finset.mem_univ _) ?_
  intro y hy z hz ht
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy hz
  funext i k
  apply hc
  have he : (Negacyclic.ofCoeffs fun j ↦ code (y i j)) =
      Negacyclic.ofCoeffs (n := N) fun j ↦ code (z i j) := by
    refine r.eq_of_eval_tail s _ _ (fun j hj ↦ congrFun ((hy j hj).symm.trans (hz j hj)) i) ?_
    intro l hl
    have e := congrFun (congrFun ht i) ⟨l.val - s.card, by omega⟩
    simp only [tail, Nat.add_sub_of_le hl, Fin.eta] at e
    exact congrArg code e
  exact congrArg (fun u ↦ u.coeffs k) he

private theorem fiber_prob (r : Split N q) {code : Fin d → ZMod q}
    (hc : Function.Injective code) (s : Finset (Fin N)) (x : Code N m d) :
    avg (fun y ↦ if ∀ j ∈ s, slots r code x j = slots r code y j then 1 else 0) ≤
      ((1 : ℝ) / d ^ m) ^ s.card := by
  rw [avg, ← Finset.sum_div, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hs : s.card ≤ N := by simpa using s.card_le_univ
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  simp only [Code, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (fiber_card_le r hc s x)) (by positivity)).trans
  push_cast
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, mul_comm m, ← Nat.add_mul,
    Nat.sub_add_cancel hs]

private theorem dot_collision (x y : Fin m → ZMod q) :
    q * avg (fun a : Fin m → ZMod q ↦ if x ⬝ᵥ a = y ⬝ᵥ a then 1 else 0) =
      1 + (if x = y then (q : ℝ) - 1 else 0) := by
  by_cases h : x = y
  · simp [h, avg_const]
  rw [ite_eq_right h, add_zero]
  let e : (Fin m → ZMod q) ≃ Matrix (Fin m) (Fin 1) (ZMod q) :=
    { toFun := fun a ↦ Matrix.of fun i _ ↦ a i
      invFun := fun b i ↦ b i 0
      left_inv := fun _ ↦ rfl
      right_inv := fun b ↦ by ext i j; fin_cases j; rfl }
  have he (a) : x ⬝ᵥ a = y ⬝ᵥ a ↔ (x - y) ᵥ* e a = 0 := by
    rw [← sub_eq_zero, ← sub_dotProduct]
    exact ⟨fun h ↦ funext fun _ ↦ h, fun h ↦ congrFun h 0⟩
  rw [avg, ← Finset.sum_div]
  simp only [he]
  rw [Equiv.sum_comp e (fun b ↦ if (x - y) ᵥ* b = 0 then (1 : ℝ) else 0),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← mul_div_assoc,
    div_eq_iff (by positivity), one_mul, mul_comm]
  have hcard := card_vecMul_field (x - y) (sub_ne_zero.mpr h) (0 : Fin 1 → ZMod q)
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_one, mul_one] at hcard ⊢
  exact_mod_cast hcard

omit [NeZero d] in
private theorem hash_collision (r : Split N q) (code : Fin d → ZMod q) (x y : Code N m d) :
    (q : ℝ) ^ N * avg (fun a ↦ if hash r code a x = hash r code a y then 1 else 0) =
      ∑ s ∈ (Finset.univ : Finset (Fin N)).powerset,
        if ∀ j ∈ s, slots r code x j = slots r code y j then ((q : ℝ) - 1) ^ s.card else 0 := by
  let f (j : Fin N) (a : Fin m → ZMod q) :=
    if slots r code x j ⬝ᵥ a = slots r code y j ⬝ᵥ a then (1 : ℝ) else 0
  have h (a : Seed N m q) : (if hash r code a x = hash r code a y then (1 : ℝ) else 0) =
      ∏ j, f j (a j) := by simp only [f, Finset.prod_boole, Finset.mem_univ, true_implies,
        funext_iff (f := hash r code a x) (g := hash r code a y), hash]
  simp only [h, avg_pi f]
  rw [show (q : ℝ) ^ N = ∏ _ : Fin N, (q : ℝ) by simp, ← Finset.prod_mul_distrib]
  simp only [f, dot_collision]
  rw [Finset.prod_one_add]
  simp only [Finset.prod_ite_zero, Finset.prod_const]

theorem mean_collision_le (r : Split N q) {code : Fin d → ZMod q}
    (hc : Function.Injective code) (m : ℕ) :
    (q : ℝ) ^ N * (∑ a : Seed N m q, (PMF.uniformOfFintype (Seed N m q) a).toReal *
      PMF.collisionProbability ((PMF.uniformOfFintype (Code N m d)).map (hash r code a))) ≤
        (1 + ((q : ℝ) - 1) / d ^ m) ^ N := by
  have hp : 0 ≤ (q : ℝ) - 1 := by
    have h := (Fact.out : q.Prime).one_le
    exact sub_nonneg.mpr (by exact_mod_cast h)
  have hcp (a : Seed N m q) :
      PMF.collisionProbability ((PMF.uniformOfFintype (Code N m d)).map (hash r code a)) =
      avg (fun x ↦ avg fun y ↦ if hash r code a x = hash r code a y then 1 else 0) := by
    rw [PMF.collisionProbability_map]
    simp only [avg, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    split <;> simp [div_eq_mul_inv]
  rw [avg_pmf]
  simp only [hcp]
  rw [avg_comm]
  rw [← avg_mul, show (1 + ((q : ℝ) - 1) / d ^ m) ^ N =
    avg (fun _ : Code N m d ↦ (1 + ((q : ℝ) - 1) / d ^ m) ^ N) from (avg_const _).symm]
  refine avg_mono fun x ↦ ?_
  rw [avg_comm, ← avg_mul]
  simp only [hash_collision]
  rw [avg_sum, show (1 + ((q : ℝ) - 1) / d ^ m) ^ N =
    ∏ _ : Fin N, (1 + ((q : ℝ) - 1) / d ^ m) by simp, Finset.prod_one_add]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [Finset.prod_const, show ((q : ℝ) - 1) / d ^ m =
    (q - 1) * ((1 : ℝ) / d ^ m) by ring, mul_pow]
  simpa only [← avg_mul, mul_ite, mul_one, mul_zero] using
    mul_le_mul_of_nonneg_left (fiber_prob r hc s x) (pow_nonneg hp s.card)

end

end SigabaNeo.Lattices.Trapdoor.MP12
