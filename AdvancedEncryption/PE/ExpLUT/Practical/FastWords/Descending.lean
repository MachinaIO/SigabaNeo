import PE.ExpLUT.Practical.FastWords.Flat

namespace AdvancedEncryption.ExpLUT.Practical.FastWords
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open FastTransform
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
abbrev RowsC (p : Params) := SpectralSampler.Row p → Fin p.n → C

/-- Recursive descent writes row k after all greater top rows, still
reading the original bottom rows and top rows at indices through k. -/
def down (p : Params) (w : Inputs) (t l : Buffer) (u : RowsC p) : ℕ → RowsC p
  | 0 => u
  | k+1 =>
    let a := down p w t l u k
    if h : k < p.mBar then
      let i : Fin p.mBar := ⟨p.mBar-1-k,by omega⟩
      Function.update a (.inl i) (bySlot p w t l a (.inl i))
    else a

variable {w : Inputs} {t l : Buffer} {u : RowsC p}

theorem down_bottom (k) (i : Fin p.tau) : down p w t l u k (.inr i) = u (.inr i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [down]
    split
    · simp [ih]
    · exact ih

theorem by_slot_top {a : RowsC p} (i : Fin p.mBar)
    (h : ∀ k ≤ i, a (.inl k) = u (.inl k)) (g : ∀ k, a (.inr k) = u (.inr k)) :
    bySlot p w t l a (.inl i) = bySlot p w t l u (.inl i) := by
  funext j
  simp only [bySlot,g]
  apply accumulate_congr
  intro k hk
  rw [h k (Finset.mem_filter.mp hk).2]

theorem down_top (hk : k ≤ p.mBar) (i : Fin p.mBar) :
    down p w t l u k (.inl i) =
      if p.mBar ≤ i.val+k then bySlot p w t l u (.inl i) else u (.inl i) := by
  induction k generalizing i with
  | zero => simp [down,i.isLt]
  | succ k ih =>
    have he : k < p.mBar := hk
    let a : Fin p.mBar := ⟨p.mBar-1-k,by omega⟩
    have ha : a.val+k+1=p.mBar := by unfold a;dsimp;omega
    rw [down,dite_eq_left he]
    by_cases h : i = a
    · subst i
      rw [Function.update_self,ite_eq_left (by omega : p.mBar ≤ a.val+(k+1))]
      apply by_slot_top
      · intro j hj
        rw [ih he.le,ite_eq_right (by omega : ¬ p.mBar ≤ j.val+k)]
      · intro j; exact down_bottom k j
    · have hne : (Sum.inl i : SpectralSampler.Row p) ≠ .inl a := fun e => h (Sum.inl.inj e)
      rw [Function.update_of_ne hne,ih he.le]
      simp only [show p.mBar ≤ i.val+(k+1) ↔ p.mBar ≤ i.val+k by omega]

def descending (p : Params) (w : Inputs) (t l : Buffer) (u : RowsC p) (r : SpectralSampler.Row p) :=
  let a := down p w t l u p.mBar
  match r with
  | .inl i => a (.inl i)
  | .inr k => fun j => (a (.inr k) j).scale (scales w).bottom

theorem descending_eq : descending p w t l u = bySlot p w t l u := by
  funext r
  cases r with
  | inl i =>
    rw [descending,down_top le_rfl,ite_eq_left (by omega : p.mBar ≤ i.val+p.mBar)]
  | inr k =>
    funext j
    rw [descending,down_bottom,bySlot]

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
