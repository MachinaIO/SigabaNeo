import PE.Impl.ExpLUT.Prog.RedKeyMidM
import PE.Impl.ExpLUT.Prog.KeyTimeEnter

/-! Moving between the register machine and the outer key-handler storage tapes. -/
namespace AdvancedEncryption.ExpLUT.Prog.RedKeyC
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.ExpLUT.Prog.RedKeyM AdvancedEncryption.ExpLUT.Prog.RedKeyMid AdvancedEncryption.ExpLUT.Prog.KeyTime
/-! ### Bounds with storage tapes -/

/-- `a` on the MVM tapes, `g` on the others. -/
def c3S (a : Fin 105 → ℕ) (g : Fin 247 → ℕ) : Fin 247 → ℕ := embedF rkE g a

theorem c3S_lo (a : Fin 105 → ℕ) (g : Fin 247 → ℕ) (j : Fin 105) : c3S a g (rkE j) = a j := by
  simp [c3S]

theorem c3S_hi (a : Fin 105 → ℕ) (g : Fin 247 → ℕ) (t : Fin 247) (ht : 105 ≤ t.val) :
    c3S a g t = g t := by
  rcases embedF_cases rkE g a t with ⟨-, h⟩ | ⟨j, hj, -⟩
  · exact h
  · have := j.isLt; rw [← hj, rkE_val] at ht; omega

theorem c3S_restrict (a : Fin 105 → ℕ) (g : Fin 247 → ℕ) : (fun j => c3S a g (rkE j)) = a := by
  funext j; exact c3S_lo a g j

theorem c3_embedF (a a' : Fin 105 → ℕ) (g : Fin 247 → ℕ) :
    embedF rkE (c3S a g) a' = c3S a' g := by
  funext t
  by_cases hlo : t.val < 105
  · have e : t = rkE ⟨t.val, hlo⟩ := Fin.ext rfl
    rw [e, embedF_apply_self, c3S_lo]
  · rcases embedF_cases rkE (c3S a g) a' t with ⟨-, h⟩ | ⟨j, hj, -⟩
    · rw [h, c3S_hi _ _ _ (by omega), c3S_hi _ _ _ (by omega)]
    · have := j.isLt; rw [← hj, rkE_val] at hlo; omega

theorem c3S_update_lo (a : Fin 105 → ℕ) (g : Fin 247 → ℕ) (j : Fin 105) (v : ℕ) :
    Function.update (c3S a g) (rkE j) v = c3S (Function.update a j v) g := by
  funext t
  by_cases ht : t = rkE j
  · subst ht; simp [c3S_lo]
  rw [Function.update_of_ne ht]
  by_cases hlo : t.val < 105
  · have e : t = rkE ⟨t.val, hlo⟩ := Fin.ext rfl
    have hne : (⟨t.val, hlo⟩ : Fin 105) ≠ j := fun h => ht (by rw [e, h])
    rw [e, c3S_lo, c3S_lo, Function.update_of_ne hne]
  · rw [c3S_hi _ _ _ (by omega), c3S_hi _ _ _ (by omega)]

theorem c3S_update_hi (a : Fin 105 → ℕ) (g : Fin 247 → ℕ) (t : Fin 247) (ht : 105 ≤ t.val)
    (v : ℕ) : Function.update (c3S a g) t v = c3S a (Function.update g t v) := by
  funext l
  by_cases hl : l = t
  · subst hl; rw [Function.update_self, c3S_hi _ _ _ ht, Function.update_self]
  rw [Function.update_of_ne hl]
  by_cases hlo : l.val < 105
  · have e : l = rkE ⟨l.val, hlo⟩ := Fin.ext rfl
    rw [e, c3S_lo, c3S_lo]
  · rw [c3S_hi _ _ _ (by omega), c3S_hi _ _ _ (by omega), Function.update_of_ne hl]

theorem c3S_top {a : Fin 105 → ℕ} {g : Fin 247 → ℕ} {M : ℕ} (ha : ∀ t, a t ≤ M)
    (hg : ∀ t, g t ≤ M) : ∀ t, c3S a g t ≤ M := by
  intro t
  by_cases hlo : t.val < 105
  · have e : t = rkE ⟨t.val, hlo⟩ := Fin.ext rfl
    rw [e, c3S_lo]; exact ha _
  · rw [c3S_hi _ _ _ (by omega)]; exact hg _

theorem c3S_mono {a a' : Fin 105 → ℕ} {g g' : Fin 247 → ℕ} (ha : a ≤ a') (hg : g ≤ g') :
    c3S a g ≤ c3S a' g' := embedF_mono rkE hg ha

theorem c3_onM (c : MVM.Code) {a b : Fin 105 → ℕ} {T : ℕ} (h : Cert (MVM.compile c) a b T)
    (g : Fin 247 → ℕ) : Cert (onM c) (c3S a g) (c3S b g) T := by
  have hf := Cert.frame rkE (a := c3S a g) (b := b) (p := MVM.compile c)
    (by rw [show (c3S a g ∘ rkE) = a from c3S_restrict a g]; exact h)
  rw [c3_embedF] at hf
  exact hf

theorem c3_tRg (r : Fin 64) : tRg r = rkE (tR r) := rfl

theorem c3_ld (a : Fin 105 → ℕ) (g : Fin 247 → ℕ) (r : Fin 64) (t : Fin 247) (ht : 105 ≤ t.val) :
    Prim.lenT (.copy (tRg r) t) (c3S a g) = c3S (Function.update a (tR r) (g t)) g := by
  show Function.update _ _ _ = _
  rw [c3S_hi _ _ _ ht, c3_tRg, c3S_update_lo]

theorem c3_st (a : Fin 105 → ℕ) (g : Fin 247 → ℕ) (r : Fin 64) (t : Fin 247) (ht : 105 ≤ t.val) :
    Prim.lenT (.copy t (tRg r)) (c3S a g) = c3S a (Function.update g t (a (tR r))) := by
  show Function.update _ _ _ = _
  rw [c3_tRg, c3S_lo, c3S_update_hi _ _ _ ht]

theorem c3_cons (a : Fin 105 → ℕ) (g : Fin 247 → ℕ) (r : Fin 64) (b : Bool) :
    Prim.lenT (.cons (tRg r) b) (c3S a g) = c3S (Function.update a (tR r) (a (tR r) + 1)) g := by
  show Function.update _ _ _ = _
  rw [c3_tRg, c3S_lo, c3S_update_lo]

theorem c3_clr (a : Fin 105 → ℕ) (g : Fin 247 → ℕ) (t : Fin 247) (ht : 105 ≤ t.val) :
    Prim.lenT (.clear t) (c3S a g) = c3S a (Function.update g t 0) := by
  show Function.update _ _ _ = _
  rw [c3S_update_hi _ _ _ ht]

end AdvancedEncryption.ExpLUT.Prog.RedKeyC
