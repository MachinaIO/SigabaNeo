import PE.ExpLUT.Practical.PackedSampler.Agreement

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

/-- The after-update barrier completes each step before the next pivot.
Each logical event is a possible atomic flag write on failure. -/
def iterate (x : Square) (b : ℕ) : ℕ → Square
  | 0 => x
  | t+1 => pivotStep (iterate x b t) (b+t)

theorem iterate_head (x : Square) (b n : ℕ) :
    iterate x b (n+1) = iterate (pivotStep x b) (b+1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate,ih,iterate,show b+(n+1)=b+1+n by omega]

theorem previous (x : Square) (i : ℕ) (hj : j<b) :
    iterate x b n i j = x i j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate,pivotStep,update,ite_eq_right (by omega),publish,ite_eq_right (by omega),ih]

def GoodPivot (x : Square) (k stop : ℕ) :=
  (x k k).re.positive ∧
  (∀ i, k < i → i<stop → (publish x k i k).valid) ∧
  (∀ i j, k<j → j ≤ i → i<stop → (rawUpdate (publish x k) k i j).valid)

theorem pivots_ok {x : Square} {A : MatC n} (ha : Agrees x b A) (h : loopOK A) :
    ∀ t<n, GoodPivot (iterate x b t) (b+t) (b+n) := by
  induction n generalizing x b with
  | zero => exact fun _ ht => by omega
  | succ n ih =>
    rw [loopOK] at h
    rintro (_|t) ht
    · rw [iterate,add_zero,GoodPivot,ha.diag]
      refine ⟨h.1,?_,?_⟩
      · intro i h₁ h₂
        let u : Fin n := ⟨i-(b+1),by omega⟩
        have he : i=b+u.succ.val := by simp only [Fin.val_succ,u];omega
        rw [he,ha.column];exact h.2.1 _
      · intro i j h₁ h₂ h₃
        let u : Fin n := ⟨i-(b+1),by omega⟩
        let v : Fin n := ⟨j-(b+1),by omega⟩
        have he : i=b+u.succ.val := by simp only [Fin.val_succ,u];omega
        have hf : j=b+v.succ.val := by simp only [Fin.val_succ,v];omega
        have hv : v ≤ u := by simp only [v,u,Fin.mk_le_mk];omega
        rw [he,hf,ha.body _ _ hv];exact h.2.2.1 _ _ hv
    · rw [iterate_head,show b+(n+1)=b+1+n by omega,show b+(t+1)=b+1+t by omega]
      exact ih ha.tail h.2.2.2 t (by omega)

theorem schedule_eq {x : Square} {A : MatC n} (ha : Agrees x b A) :
    Agrees (iterate x b n) b (inPlace A) := by
  induction n generalizing x b with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    intro i j h
    rw [iterate_head,inPlace]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,add_zero,previous _ _ (Nat.lt_succ_self b)]
      cases i using Fin.cases with
      | zero => simp [pivotStep,update,publish,ha.diag]
      | succ i =>
        rw [pivotStep,update,ite_eq_right (by omega),ha.column];simp only [Fin.cons_succ,Fin.cons_zero]
    | succ j =>
      cases i using Fin.cases with
      | zero => simp at h
      | succ i =>
        simp only [Fin.cons_succ,Fin.val_succ]
        rw [show b+(i.val+1)=b+1+i.val by omega,show b+(j.val+1)=b+1+j.val by omega]
        exact ih ha.tail _ _ (Nat.le_of_succ_le_succ h)

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
