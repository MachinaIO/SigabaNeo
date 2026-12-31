import SigabaNeoStd.Lattices.Trapdoor.MP12.Radix
import SigabaNeoStd.Lattices.Trapdoor.MP12.Vector

/-!
# A positional gadget with any number of redundant high digits

Each extra digit has its own independent Gaussian. Its contribution is
removed modulo q before the minimal prefix is sampled, avoiding powers
past the modulus in a finite implementation.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open scoped ENNReal
noncomputable section

variable {ℓ : ℕ}

open Digits
variable {q b n a k : ℕ} {g : ℝ} [NeZero q]

namespace Radix

def sample (h : Radix q b n g ℓ) (r : ℕ) (v : ZMod q) : PMF (ZV (n+1+r)) :=
  (vector (fun _ : Fin r ↦ scalar (show 7 ≤ g by linarith [h.width_ge, one_le_amp ℓ]) 0)).bind fun y ↦
    (h.core (v - (b:ZMod q)^(n+1) * (total b y : ZMod q))).map fun x ↦ Fin.append x y

omit [NeZero q] in
theorem sample_apply (h : Radix q b n g ℓ) (v : ZMod q) (x : ZV (n+1)) (y : ZV k) :
    h.sample k v (Fin.append x y) =
      vector (fun _ ↦ scalar (show 7 ≤ g by linarith [h.width_ge, one_le_amp ℓ]) 0) y *
        h.core (v - (b:ZMod q)^(n+1) * (total b y : ZMod q)) x := by
  have inj {x' : ZV (n+1)} {y' : ZV k} (he : Fin.append x y = Fin.append x' y') :
      (x,y) = (x',y') := (Fin.appendEquiv (n+1) k).injective he
  rw [sample, PMF.bind_apply, tsum_eq_single y]
  · rw [PMF.map_apply, tsum_eq_single x]
    · simp
    · intro t ht
      rw [ite_eq_right]
      exact fun he ↦ ht (congrArg Prod.fst (inj he)).symm
  · intro t ht
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro z
    rw [ite_eq_right]
    exact fun he ↦ ht (congrArg Prod.snd (inj he)).symm

theorem total_append (b : ℕ) (x : ZV n) (y : ZV k) :
    total b (Fin.append x y) = total b x + (b:ℤ)^n * total b y := by
  simp only [total, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Fin.val_castAdd, Fin.val_natAdd, Finset.mul_sum, pow_add, mul_assoc]

theorem sq_append (x : ZV n) (y : ZV k) :
    sq (realV (Fin.append x y)) = sq (realV x) + sq (realV y) := by
  simp only [sq, realV, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem law (h : Radix q b n g ℓ) (r : ℕ) :
    Balanced ℓ (n+1+r) (h.sample r) (fun z ↦ (total b z : ZMod q))
      (fun z ↦ rho (sq (realV z) / g^2)) := by
  obtain ⟨d, hd, ht, hl⟩ := h.core_law
  have hs : floorWidth ℓ ≤ g := by unfold floorWidth; linarith [h.width_ge, amp_pos ℓ]
  refine ⟨d * ENNReal.ofReal g ^ r,
    ENNReal.mul_pos hd.ne' (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr h.g_pos) _).ne',
    ENNReal.mul_lt_top ht (ENNReal.pow_lt_top ENNReal.ofReal_lt_top), fun v z ↦ ?_⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := (Fin.appendEquiv (α := ℤ) (n+1) r).surjective z
  change Band ℓ _ (h.sample _ v (Fin.append x y) * _)
    (if (total b (Fin.append x y) : ZMod q) = v then rho (sq (realV (Fin.append x y))/g^2) else 0)
  rw [sample_apply, mul_comm (vector _ _), mul_mul_mul_comm, total_append, sq_append, add_div,
    rho_add]
  push_cast
  have l := (hl (v - (b:ZMod q)^(n+1) * (total b y : ZMod q)) x).mul (spherical_law hs y)
  simpa only [eq_sub_iff_add_eq, ite_mul, zero_mul] using l

end Radix

variable {w : ℕ}

/-- Public constraints for any positional expansion, including redundant digits. -/
structure Profile (q b w : ℕ) (g : ℝ) (ℓ : ℕ := 0) : Prop where
  modulus : 2 ≤ q
  base : 2 ≤ b
  cover : q ≤ b^w
  width : 8 * (min b q : ℕ) * amp ℓ ≤ g

namespace Profile

omit [NeZero q] in
theorem prefixRadix (h : Profile q b w g ℓ) : Radix q b (Nat.clog b q - 1) g ℓ where
  base := h.base
  minimal := Nat.pow_pred_clog_lt_self h.base h.modulus
  cover := by
    rw [Nat.sub_add_cancel (Nat.clog_pos h.base h.modulus)]
    exact Nat.le_pow_clog h.base q
  width := h.width

omit [NeZero q] in
theorem count (h : Profile q b w g ℓ) :
    Nat.clog b q - 1 + 1 + (w - Nat.clog b q) = w := by
  rw [Nat.sub_add_cancel (Nat.clog_pos h.base h.modulus),
    Nat.add_sub_of_le (Nat.clog_le_of_le_pow h.cover)]

def sample (h : Profile q b w g ℓ) (v : ZMod q) : PMF (ZV w) :=
  h.count ▸ h.prefixRadix.sample (w - Nat.clog b q) v

theorem law (h : Profile q b w g ℓ) :
    Balanced ℓ w h.sample (fun z ↦ (total b z : ZMod q))
      (fun z ↦ rho (sq (realV z) / g^2)) := by
  have castLaw {u : ℕ} (f : ZMod q → PMF (ZV u)) (e : u = w)
      (hf : Balanced ℓ u f (fun z ↦ (total b z : ZMod q)) (fun z ↦ rho (sq (realV z) / g^2))) :
      Balanced ℓ w (fun v ↦ e ▸ f v) (fun z ↦ (total b z : ZMod q))
        (fun z ↦ rho (sq (realV z) / g^2)) := by subst u; exact hf
  exact castLaw _ h.count (h.prefixRadix.law _)

end Profile

/-- A column order is part of the interface. One row of the ring gadget
has a separate integer equation for each coefficient. -/
def blocks (e : Fin a × Fin w ≃ Fin k) : (Fin a → ZV w) ≃ ZV k :=
  (Equiv.curry (Fin a) (Fin w) ℤ).symm.trans (Equiv.arrowCongr e (Equiv.refl _))

def gadget (q b : ℕ) (e : Fin a × Fin w ≃ Fin k) (z : ZV k) : Fin a → ZMod q :=
  fun i ↦ (total b (fun j ↦ z (e (i,j))) : ZMod q)

theorem gadget_blocks (q b : ℕ) (e : Fin a × Fin w ≃ Fin k) (z : Fin a → ZV w) :
    gadget q b e (blocks e z) = fun i ↦ (total b (z i) : ZMod q) := by
  funext i
  have he (j : Fin w) : blocks e z (e (i,j)) = z i j := by
    change (Function.uncurry z) (e.symm (e (i,j))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  simp only [gadget, he]

theorem sq_blocks (e : Fin a × Fin w ≃ Fin k) (z : Fin a → ZV w) :
    sq (realV (blocks e z)) = ∑ i, sq (realV (z i)) := by
  simp only [sq, realV, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)

def sampleG (h : Profile q b w g ℓ) (e : Fin a × Fin w ≃ Fin k)
    (v : Fin a → ZMod q) : PMF (ZV k) :=
  (vector fun i ↦ h.sample (v i)).map (blocks e)

theorem sampleG_law (h : Profile q b w g ℓ) (e : Fin a × Fin w ≃ Fin k) :
    Balanced ℓ k (sampleG h e) (gadget q b e) (fun z ↦ rho (sq (realV z) / g^2)) := by
  obtain ⟨d, hd, ht, hl⟩ := h.law.vectorize a
  have hcard : a*w = k := by simpa using Fintype.card_congr e
  rw [hcard] at hl
  refine ⟨d, hd, ht, fun v z ↦ ?_⟩
  obtain ⟨z,rfl⟩ := (blocks e).surjective z
  rw [sampleG, Cslib.Probability.PMF.map_apply_of_injective _ (blocks e).injective,
    gadget_blocks]
  simp only [sq_blocks, Finset.sum_div, rho_sum]
  exact hl v z

theorem Balanced.correct {α β : Type} [DecidableEq β] {law : β → PMF α}
    {synd : α → β} {weight : α → ℝ≥0∞} (h : Balanced ℓ k law synd weight)
    {v : β} {z : α} (hz : z ∈ (law v).support) : synd z = v := by
  by_contra he
  obtain ⟨d, hd, _, hl⟩ := h
  have l := hl v z
  rw [ite_eq_right he] at l
  exact (PMF.mem_support_iff _ _).mp hz ((mul_eq_zero.mp l.eq_zero).resolve_right hd.ne')

theorem sampleG_correct (h : Profile q b w g ℓ) (e : Fin a × Fin w ≃ Fin k)
    (v : Fin a → ZMod q) {z : ZV k} (hz : z ∈ (sampleG h e v).support) :
    gadget q b e z = v := (sampleG_law h e).correct hz

end
end SigabaNeo.Lattices.Trapdoor.MP12
