import PE.ExpLUT.Practical.PackedSampler.Pivot

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

def Agrees (x : Square) (b : ℕ) (A : MatC n) :=
  ∀ i j, j ≤ i → x (b+i.val) (b+j.val) = A i j

variable {x : Square} {A : MatC (n+1)}

theorem Agrees.diag (h : Agrees x b A) : x b b = A 0 0 :=
  by simpa only [Fin.val_zero,add_zero] using h 0 0 le_rfl

theorem Agrees.column (h : Agrees x b A) (i : Fin n) :
    publish x b (b+i.succ.val) b = divided A i := by
  rw [publish_eq,divided,divided,corner,corner,h i.succ 0 (Fin.zero_le _),h 0 0 le_rfl]

theorem Agrees.body (h : Agrees x b A) (i j : Fin n) (hj : j ≤ i) :
    rawUpdate (publish x b) b (b+i.succ.val) (b+j.succ.val) = rankOne A i j := by
  rw [rawUpdate,h.column,h.column,rankOne]
  rw [show publish x b b b = A 0 0 by simp [publish,h.diag],
    show publish x b (b+i.succ.val) (b+j.succ.val) = A i.succ j.succ by
      rw [publish,ite_eq_right (by simp only [Fin.val_succ];omega),h _ _ (Nat.succ_le_succ hj)]]

theorem Agrees.tail (h : Agrees x b A) :
    Agrees (pivotStep x b) (b+1) (trailing A) := by
  intro i j hj
  rw [pivotStep,update,trailing,show b+1+i.val=b+i.succ.val by rw [Fin.val_succ];omega,
    show b+1+j.val=b+j.succ.val by rw [Fin.val_succ];omega,ite_eq_left (by simp only [Fin.val_succ];omega),h.body i j hj]
  simp only [Fin.val_succ,Nat.add_left_cancel_iff,Nat.add_right_cancel_iff,Fin.val_inj]

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
