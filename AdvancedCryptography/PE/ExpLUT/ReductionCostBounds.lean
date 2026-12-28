import PE.ExpLUT.ReductionCostPoly

/-!
# Polynomial majorants with a tracked degree in the second variable

The variables in a bound are either the index and the cost of the adversary, or the two
envelopes for the reduction's constants. Only the degree in the second variable matters.
-/

namespace AdvancedCryptography.ExpLUT.Red.Cost

structure Axes (α : Type) where
  x : α → ℕ
  y : α → ℕ
  ok : α → Prop := fun _ ↦ True

abbrev Point := ℕ × ℕ

def plane : Axes Point := ⟨Prod.fst, Prod.snd, fun _ ↦ True⟩

def Est {α : Type} (a : Axes α) (k : ℕ) (f : α → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ u, a.ok u → f u ≤ c * (a.x u + 1) ^ d * (a.y u + 1) ^ k

abbrev Poly := Est plane

namespace Est

variable {α : Type} {a : Axes α} {k l : ℕ} {f g : α → ℕ}

theorem le (h : Est a k f) (h' : ∀ u, a.ok u → g u ≤ f u) : Est a k g := by
  obtain ⟨c, d, hf⟩ := h
  exact ⟨c, d, fun u hu ↦ (h' u hu).trans (hf u hu)⟩

theorem mono (h : Est a k f) (hk : k ≤ l) : Est a l f := by
  obtain ⟨c, d, hf⟩ := h
  exact ⟨c, d, fun u hu ↦ (hf u hu).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk))⟩

theorem weaken {a' : Axes α} (h : Est a k f) (hu : a'.x = a.x) (hv : a'.y = a.y)
    (hp : ∀ w, a'.ok w → a.ok w) : Est a' k f := by
  obtain ⟨c, d, hf⟩ := h
  exact ⟨c, d, fun w hw ↦ by rw [hu, hv]; exact hf w (hp w hw)⟩

theorem const (n : ℕ) : Est a k (fun _ ↦ n) := by
  refine ⟨n, 0, fun u _ ↦ ?_⟩
  rw [pow_zero, mul_one]
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem x : Est a 0 a.x := by
  exact ⟨1, 1, fun u _ ↦ by simp⟩

theorem y : Est a 1 a.y := by
  exact ⟨1, 0, fun u _ ↦ by simp⟩

theorem add (h : Est a k f) (h' : Est a k g) : Est a k (fun u ↦ f u + g u) := by
  obtain ⟨c, d, hf⟩ := h
  obtain ⟨b, e, hg⟩ := h'
  refine ⟨c + b, d + e, fun u hu ↦ ?_⟩
  rw [add_mul, add_mul]
  refine Nat.add_le_add ((hf u hu).trans ?_) ((hg u hu).trans ?_) <;>
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
      (by omega)))

theorem mul (h : Est a k f) (h' : Est a l g) : Est a (k + l) (fun u ↦ f u * g u) := by
  obtain ⟨c, d, hf⟩ := h
  obtain ⟨b, e, hg⟩ := h'
  refine ⟨c * b, d + e, fun u hu ↦ (Nat.mul_le_mul (hf u hu) (hg u hu)).trans_eq ?_⟩
  ring

theorem pow (h : Est a k f) (n : ℕ) : Est a (k * n) (fun u ↦ f u ^ n) := by
  obtain ⟨c, d, hf⟩ := h
  refine ⟨c ^ n, d * n, fun u hu ↦ (Nat.pow_le_pow_left (hf u hu) n).trans_eq ?_⟩
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]

theorem sum {β : Type} (l : List β) (F : β → α → ℕ) (h : ∀ z ∈ l, Est a k (F z)) :
    Est a k (fun u ↦ (l.map fun z ↦ F z u).sum) := by
  induction l with
  | nil => simpa using (Est.const (a := a) (k := k) 0)
  | cons z l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h z (by simp)).add (ih fun t ht ↦ h t (by simp [ht]))

theorem compose {F : Point → ℕ} (h : Poly k F) (hx : Est a 0 f) (hy : Est a 1 g) :
    Est a k (fun u ↦ F (f u, g u)) := by
  obtain ⟨c, d, hF⟩ := h
  have hu := (Est.const (a := a) (k := 0) c).mul ((hx.add (.const 1)).pow d)
  have hv := (hy.add (.const 1)).pow k
  rw [Nat.zero_mul, Nat.add_zero] at hu
  rw [Nat.one_mul] at hv
  have H := hu.mul hv
  rw [Nat.zero_add] at H
  exact H.le fun u _ ↦ hF (f u, g u) trivial

theorem witness (h : Est a k f) :
    ∃ F, Poly k F ∧ ∀ u, a.ok u → f u ≤ F (a.x u, a.y u) := by
  obtain ⟨c, d, h⟩ := h
  exact ⟨fun p ↦ c * (p.1 + 1) ^ d * (p.2 + 1) ^ k, ⟨c, d, fun _ _ ↦ le_rfl⟩, h⟩

theorem of_Bd {cls : String → Option Cls} {g : (String → ℕ) → ℕ} (h : Bd cls k g)
    (E : α → String → ℕ) (hX : ∀ u, a.ok u → 1 ≤ a.x u)
    (hG : ∀ u, a.ok u → Good cls (a.x u) (a.y u) (E u)) : Est a k (fun u ↦ g (E u)) := by
  obtain ⟨c, d, H⟩ := h
  exact ⟨c, d, fun u hu ↦ (H _ _ (E u) (hX u hu) (hG u hu)).trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) d)))⟩

end Est

end AdvancedCryptography.ExpLUT.Red.Cost
