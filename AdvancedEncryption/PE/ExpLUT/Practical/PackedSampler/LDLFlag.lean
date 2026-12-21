import PE.ExpLUT.Practical.PackedSampler.LDL
import PE.ExpLUT.Practical.PackedSampler.Init

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

def StepSafe (x : Square) (k : ℕ) :=
  (x k k).re.positive ∧
  (∀ i, k < i → i<M → (publish x k i k).valid) ∧
  (∀ i j, k<j → j ≤ i → i<M → (rawUpdate (publish x k) k i j).valid)

theorem step_safe (o : Order) (x : Square) (hk : k<M)
    (h : GoodPivot (iterate x 0 k) k M) :
    StepSafe (squareOf (schedule o x k)) k := by
  have hp := scheduled o x hk.le
  have he (r : ℕ) (hr : r<M) (s : ℕ) :
      publish (squareOf (schedule o x k)) k r s = publish (iterate x 0 k) k r s := by
    simp only [publish,squareOf,hp r hr,hp k hk]
  refine ⟨?_,?_,?_⟩
  · unfold squareOf;rw [hp k hk];exact h.1
  · intro i hi hu;rw [he i hu];exact h.2.1 i hi hu
  · intro i j hj hji hi
    have hb := h.2.2 i j hj hji hi
    simp only [rawUpdate,he i hi,he k hk,he j (hji.trans_lt hi)] at hb ⊢
    exact hb

theorem interleaved_safe (o : Order) {ms : Master} (h : MasterOf ms I)
    (ha : Admitted calendarProfile I.T 21000) (s : Coeff) (z : Square) :
    let start := initSquare (cache ms) s z
    Clear (fun k : Fin M => StepSafe (squareOf (schedule o start k)) k) ∧
    (∀ i j : Fin M, j ≤ i → storeOK (scheduledBlock o start i j)) := by
  have hc := calendar_checked_words I ha
  obtain ⟨_,hp,hf⟩ := factor_valid h hc s z
  refine ⟨sticky_success fun k => step_safe o _ k.isLt (hp k k.isLt),?_⟩
  intro i j hj
  rw [scheduled_eq o _ i.isLt hj]
  exact hf _ _ hj

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
