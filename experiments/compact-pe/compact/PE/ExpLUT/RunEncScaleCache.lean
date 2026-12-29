import PE.ExpLUT.RunEncSchoolbook
import PE.ExpLUT.RunEncScaleRows

/-! Cache the gadget row once per tensor, then form its outer product with VA. -/

noncomputable section
set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.ScaleRows

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim

def cache (x : RB) : Node :=
  .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"]
    [{buf := "one"}, {buf := x.name}] [{buf := "g2"}]

def product : Node := .seq [
  Schoolbook.clear,
  Schoolbook.grid .VA .g2 ⟨0, [("j", "N")]⟩ ⟨0, [("col", "N")]⟩,
  Schoolbook.foldAt .big2 ⟨0, [("j", .mul "C2" "N"), ("col", "N")]⟩]

def products : Node := .loop "j" "G4" (.loop "col" "C2" product)

variable {D : Dims} {κ S : ℕ} {env : String → ℕ} {s : Store} {σ : RB → ℕ → Rg D}

theorem product_eq (u v : ℕ → Rg D) (j c : ℕ) (hc : c < C2 D) :
    u j * scaleGF D (oneF D) v c = scaleGF D u v (j * C2 D + c) := by
  rw [← row_eq u v j c hc]
  simp [scaleGF, oneF, mul_assoc]

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable {H : Handler m} (hH0 : H.coins 0 = pure [])

include hH0 in
theorem out_cache {x : RB} (v : ℕ → Rg D) (hr : Rep D κ s σ)
    (hN : env "N" = D.N) (hK : env "K" = D.K)
    (hx : 2 ≤ x.len D κ) (hone : σ .one = oneF D)
    (hv : ∀ r < 2, σ x (0 + r) = v r) :
    Out D κ S H (cache x) env s (Function.update σ .g2 (scaleGF D (oneF D) v)) := by
  have hz : (⟨0, []⟩ : Index).eval κ env = 0 * D.N := by simp [Index.eval, Size.eval]
  obtain ⟨t, ht, hrep, hl⟩ := out_ScaleG (S := S) (mm := 1) (b0 := .one) (b1 := x)
    (bo := .g2) (ps := [1, "N", "K"]) hH0 (oneF D) v hr
    (by simp [pvOf, Size.eval, hN, hK]) hK hz (by simp [RB.len]) hz (by simpa using hx)
    hz (by simp [RB.len, C2]) (fun r _ => by rw [hone, Nat.zero_add]) hv
  rw [Nat.one_mul] at hrep
  exact ⟨t, ht, rep_full (b := .g2) hrep, hl⟩

set_option maxHeartbeats 1400000 in
include hH0 in
/-- The nested loops extend a single prefix in row-major order. -/
theorem out_products (u v : ℕ → Rg D) (hu16 : ∀ j, cnorm (u j) ≤ 16) (hr : Rep D κ s σ)
    (hN : env "N" = D.N) (hK : env "K" = D.K)
    (hc : env "C2" = C2 D) (hg : env "G4" = G4 D)
    (hu : ∀ j < G4 D, σ .VA (0 + j) = u j) (hv : σ .g2 = scaleGF D (oneF D) v) :
    ∃ w, Out D κ S H products env s
      (Function.update (Function.update σ .x1 w) .big2 (scaleGF D u v)) := by
  let f := scaleGF D u v
  let state := fun n w => Function.update (Function.update σ .x1 w) .big2 (upd (σ .big2) 0 n f)
  let I := fun n t => ∃ w, Rep D κ t (state n w) ∧
    ∀ a, (∀ b : RB, b.name ≠ a) → t.lookup a = s.lookup a
  have hi : I (0 * C2 D) s := by
    have he : upd (σ .big2) 0 (0 * C2 D) f = σ .big2 := by funext r; simp [upd]
    exact ⟨σ .x1, by simpa only [state, he, Function.update_eq_self] using hr, fun _ _ => rfl⟩
  have hG : ("G4" : Size).eval κ env = G4 D := hg
  suffices hrow : ∀ j < ("G4" : Size).eval κ env, ∀ t, I (j * C2 D) t →
      ∃ t', Node.run (explutCircuit S) κ H (.loop "col" "C2" product) (bindVar env "j" j) t =
        pure t' ∧ I ((j + 1) * C2 D) t' by
    obtain ⟨t, ht, w, hrep, hl⟩ := ex_loop (I := fun j => I (j * C2 D)) hi hrow
    rw [hG, volume] at hrep
    have he : (Function.update σ .x1 w) RB.big2 = σ .big2 := by simp
    simp only [state, ← he] at hrep
    exact ⟨w, t, ht, rep_full (b := .big2) hrep, hl⟩
  intro j hj t ht
  rw [hG] at hj
  have hC : ("C2" : Size).eval κ (bindVar env "j" j) = C2 D := by simp [Size.eval, bindVar, hc]
  rw [Nat.succ_mul]
  suffices step : ∀ c < ("C2" : Size).eval κ (bindVar env "j" j), ∀ a, I (j * C2 D + c) a →
      ∃ b, Node.run (explutCircuit S) κ H product (bindVar (bindVar env "j" j) "col" c) a =
        pure b ∧ I (j * C2 D + c + 1) b by
    obtain ⟨b, hb, hi'⟩ := ex_loop (I := fun c => I (j * C2 D + c)) (s := t) ht step
    rw [hC] at hi'
    exact ⟨b, hb, hi'⟩
  intro c hc' a ha
  rw [hC] at hc'
  have hbound : j * C2 D + C2 D ≤ CD D := by
    rw [← Nat.succ_mul, ← volume]
    exact Nat.mul_le_mul_right _ hj
  let e := bindVar (bindVar env "j" j) "col" c
  have hk : e "K" = D.K := by simp [e, bindVar, hK]
  have hn : e "N" = D.N := by simp [e, bindVar, hN]
  obtain ⟨w,ha,hlk⟩ := ha
  obtain ⟨a',ha',hia⟩ := Schoolbook.run_clear (S := S) hH0 ha hk hn
  obtain ⟨b,he,hf,hrb,hs,hlb⟩ := Schoolbook.run_grid (S := S) (bx := .VA) (byy := .g2)
    (p := j) (o := c) (x := u j) (y := scaleGF D (oneF D) v c)
    (ix := ⟨0, [("j", "N")]⟩) (iy := ⟨0, [("col", "N")]⟩)
    hH0 hia hk hn
    (by intros; simp [Index.eval, Size.eval, Schoolbook.ijEnv, e, bindVar, hN, Nat.mul_comm])
    (by intros; simp [Index.eval, Size.eval, Schoolbook.ijEnv, e, bindVar, hN, Nat.mul_comm])
    hc' hj (by decide) (by decide) (by simpa [state] using hu j hj) (by simp [state, hv]) (hu16 j)
  have hp := Schoolbook.fold_eq hs
  have hrb' : Rep D κ b (state (j*C2 D+c) (Schoolbook.pack D hf)) := by
    unfold state at hrb ⊢
    rw [Function.update_comm (show RB.big2 ≠ RB.x1 by decide), Function.update_idem] at hrb
    exact hrb
  unfold product
  apply ex_seq
  rw [Node.runAll_cons,ha',LawfulFailure.pure_eq,pure_bind,Node.runAll_cons,he,
    LawfulFailure.pure_eq,pure_bind]
  refine ex_out (Schoolbook.out_fold (bo := .big2) (o := j * C2 D + c) hH0
    (Schoolbook.pack D hf 0) (Schoolbook.pack D hf 1) hrb' hn hk
    (by intro z; simp [Index.eval,Size.eval,e,bindVar,hN,hc]; ring)
    (by simp only [RB.len]; omega)
    (by simp [state]) (by simp [state])) fun t' hr' hl' => ?_
  refine ex_nil ⟨Schoolbook.pack D hf, ?_, fun x hx => (hl' x hx).trans ((hlb x hx).trans (hlk x hx))⟩
  simp only [state, Function.update_self, Function.update_idem] at hr'
  rw [append_write _ _ _ _ _ (fun r hr => by
    rw [show r = 0 by omega, Nat.add_zero, hp]
    exact product_eq u v j c hc')] at hr'
  exact hr'

end AdvancedCryptography.ExpLUT.Arch.EncRun.ScaleRows
