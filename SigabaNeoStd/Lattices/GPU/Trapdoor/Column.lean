import SigabaNeoStd.Lattices.GPU.Trapdoor.Batches
import SigabaNeoStd.Lattices.GPU.Trapdoor.Ranges

/-!
# A finite stream for one gadget syndrome

Excess high digits are sampled first, followed by a modular lift and
descending conditional Gaussian draws. The last remainder costs no coins.
The support proof also rules out failure of the signed digit range checks.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

namespace Geometric

open SigabaNeo.Lattices.Trapdoor.MP12.Stream Digits

variable {α : Type} {b n w : ℕ} (pr : Radix 2013265921 b n (Profile.G b) 0)

def descending : (i : ℕ) → i ≤ n → ℤ → (ZV (i+1) → α) → Plan α i
  | 0, _, x, finish => .done (finish (fun _ ↦ x))
  | i+1, hi, x, finish =>
      .step (@proposal (Digits.width b (Profile.G b) i) (center b i x) (digitHalf b) (digit_scale pr i hi).ne) fun z ↦
        descending i (Nat.le_of_succ_le hi) (remaining b i x z) (fun y ↦ finish (Fin.snoc y z))

theorem descending_models (i : ℕ) (hi : i ≤ n) (x : ℤ) (finish : ZV (i+1) → α) :
    Models (1/2^180) (249/1000) (descending pr i hi x finish)
      ((Digits.draw b (Profile.G b) i (fun j hj ↦ pr.digits j (hj.trans_le hi)) x).map finish) := by
  induction i generalizing x with
  | zero =>
    rw [descending, Digits.draw.eq_1 (ℓ := 0) b (Profile.G b) x (fun j hj ↦ pr.digits j (hj.trans_le hi)),
      PMF.pure_map]
    exact .done _
  | succ i ih =>
    let p := digit_scale pr i hi
    let := p.ne
    rw [descending, Digits.draw.eq_2 (ℓ := 0) b (Profile.G b) x i (fun j hj ↦ pr.digits j (hj.trans_le hi)),
      PMF.map_bind]
    apply proposal_step p (rate_ge p _)
    intro z
    rw [PMF.map_comp]
    exact ih _ _ _

theorem descending_reach {i : ℕ} {hi : i ≤ n} {x : ℤ} {finish : ZV (i+1) → α} {v : α}
    (h : (descending pr i hi x finish).Reach v)
    (hx : |(x:ℝ)| ≤ 32 * Profile.G b * Real.sqrt (Digits.norm b i)) :
    ∃ y, finish y = v ∧ total b y = x ∧ ∀ j, |(y j:ℝ)| ≤ 64 * Profile.G b := by
  induction i generalizing x with
  | zero =>
    rw [descending] at h
    cases h
    refine ⟨fun _ ↦ x, rfl, by simp [total], fun _ ↦ ?_⟩
    simp only [Digits.norm, Real.sqrt_one, mul_one] at hx
    linarith [pr.g_pos]
  | succ i ih =>
    rw [descending] at h
    cases h with
    | @step _ _ _ z _ hz hnext =>
      let p := digit_scale pr i hi
      let := p.ne
      have hd := digit_range pr.base pr.g_pos x z
        (i := i) hx ((proposal_support hz).trans (by gcongr; exact p.lower))
      obtain ⟨y, he, ht, hy⟩ := ih hnext hd.2
      refine ⟨Fin.snoc y z, he, ?_, ?_⟩
      · unfold total at ht ⊢
        unfold remaining at ht
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last,
          ht, sub_add_cancel]
      · intro j
        cases j using Fin.lastCases with
        | last => simpa using hd.1
        | cast j => simpa using hy j

def liftPlan (v : ZMod 2013265921) (finish : ZV (n+1) → α) : Plan α (n+1) :=
  .step (@proposal (Radix.liftWidth 2013265921 b n (Profile.G b)) (Radix.liftCenter v) (liftHalf b n) (lift_scale pr).ne) fun j ↦
    descending pr n le_rfl (Radix.liftTarget v j) finish

theorem liftPlan_models (v : ZMod 2013265921) (finish : ZV (n+1) → α) :
    Models (1/2^180) (249/1000) (liftPlan pr v finish) ((pr.core v).map finish) := by
  let p := lift_scale pr
  let := p.ne
  rw [liftPlan, Radix.core, PMF.map_bind]
  exact proposal_step p (rate_ge p _) (fun _ ↦ descending_models pr _ le_rfl _ _)

theorem liftPlan_reach {v : ZMod 2013265921} {finish : ZV (n+1) → α} {u : α}
    (h : (liftPlan pr v finish).Reach u) :
    ∃ y, finish y = u ∧ (total b y : ZMod 2013265921) = v ∧
      ∀ j, |(y j:ℝ)| ≤ 64 * Profile.G b := by
  cases h with
  | @step _ _ _ z _ hz hnext =>
    let p := lift_scale pr
    let := p.ne
    have ht := lift_range (b := b) (n := n) pr.g_pos v z
      ((proposal_support hz).trans (by gcongr; exact p.lower))
    obtain ⟨y, he, hy, hr⟩ := descending_reach pr hnext ht
    exact ⟨y, he, by rw [hy, Radix.liftTarget_mod], hr⟩

def column (r : ℕ) (v : ZMod 2013265921) : Plan (ZV (n+1+r)) (n+1+r) :=
  batch (gadget_scale pr.base) r fun y ↦
    liftPlan pr (v - (b:ZMod 2013265921)^(n+1) * (total b y : ZMod 2013265921))
      fun x ↦ Fin.append x y

theorem column_models (r : ℕ) (v : ZMod 2013265921) :
    Models (1/2^180) (249/1000) (column pr r v) (pr.sample r v) :=
  batch_models (gadget_scale pr.base) (rate_ge (gadget_scale pr.base) 0)
    (fun _ ↦ liftPlan_models pr _ _)

theorem column_reach {r : ℕ} {v : ZMod 2013265921} {z : ZV (n+1+r)}
    (h : (column pr r v).Reach z) :
    (total b z : ZMod 2013265921) = v ∧ ∀ j, |(z j:ℝ)| ≤ 64 * Profile.G b := by
  unfold column at h
  obtain ⟨y, hy, hp⟩ := batch_reach _ h
  obtain ⟨x, rfl, ht, hx⟩ := liftPlan_reach pr hp
  constructor
  · rw [Radix.total_append]
    push_cast
    rw [ht, sub_add_cancel]
  · intro j
    cases j using Fin.addCases with
    | left j => simpa using hx j
    | right j =>
      rw [Fin.append_right]
      linarith [hy j, gadget_eq b, pr.g_pos]

variable (p : Profile 2013265921 b w (Profile.G b) 0)

def gadgetPlan (v : ZMod 2013265921) : Plan (ZV w) w :=
  p.count ▸ column p.prefixRadix (w - Nat.clog b 2013265921) v

theorem gadgetPlan_models (v : ZMod 2013265921) :
    Models (1/2^180) (249/1000) (gadgetPlan p v) (p.sample v) := by
  have castModels {m : ℕ} (a : Plan (ZV m) m) (d : PMF (ZV m)) (e : m = w)
      (h : Models (1/2^180) (249/1000) a d) :
      Models (1/2^180) (249/1000) (α := ZV w) (k := w) (e ▸ a) (e ▸ d) := by
    subst m
    exact h
  exact castModels _ _ p.count (column_models _ _ v)

theorem gadgetPlan_reach {v : ZMod 2013265921} {z : ZV w}
    (hz : (gadgetPlan p v).Reach z) :
    (total b z : ZMod 2013265921) = v ∧ ∀ j, |(z j:ℝ)| ≤ 64 * Profile.G b := by
  have castReach {m : ℕ} (a : Plan (ZV m) m) (e : m = w)
      (h : ∀ x, a.Reach x → (total b x : ZMod 2013265921) = v ∧
        ∀ j, |(x j:ℝ)| ≤ 64 * Profile.G b) (he : (e ▸ a : Plan (ZV w) w).Reach z) :
      (total b z : ZMod 2013265921) = v ∧ ∀ j, |(z j:ℝ)| ≤ 64 * Profile.G b := by
    subst m
    exact h _ he
  exact castReach _ p.count (fun _ h ↦ column_reach _ h) hz

end Geometric

end
end SigabaNeo.Lattices.GPU.Trapdoor
