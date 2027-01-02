import PE.ExpLUT.ReductionKeyVDiag

/-!
# The initial block and one call to `VPK`

The circuit copies the transformed helper into only the first row of `Gt`. The second
row remains zero. The product then occupies a new block in `Vr`, and the last loop
subtracts the embedded identity from that block.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key

open SigabaNeo.Encode

open SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib Matrix
open Arch Dim Arch.EncRun Oracle

variable {C : Consts} {A : Implementation} {kA : ℕ} {a : Algorithm} {s : Store}
    {F : String → List ℕ} {σ : KB → ℕ → Rg C.D}

/-- The invariant common to each completed block, with a condition on the stack. -/
def VDone (C : Consts) (F : String → List ℕ) (σ : KB → ℕ → Rg C.D)
    (Q : (ℕ → Rg C.D) → Prop) (G : String → List ℕ) : Prop :=
  ∃ τ, KRep C G τ ∧ VOther F G ∧ (∀ b ∉ vW, τ b = σ b) ∧
    VZeroRow C.D (τ .Gt) ∧ Q (τ .Vr)

/-- Introduce the new representation with separate equations for the written and untouched
buffers. The next node can now use an abstract representation. -/
theorem v_out {n : Node} {ns : List Node} {env : String → ℕ} {b : KB} {f : ℕ → Rg C.D}
    {Q : (String → List ℕ) → Prop}
    (h : KOut C A kA a s n env F (Function.update σ b f))
    (k : ∀ G τ, KRep C G τ → VOther F G → (∀ c, c ≠ b → τ c = σ c) → τ b = f →
      KEx C A kA a s ns env G Q) : KEx C A kA a s (n :: ns) env F Q :=
  kx_out h fun G hr hu ↦
    k G _ hr hu (fun _ hc ↦ Function.update_of_ne hc _ _) (Function.update_self ..)

theorem vInit_run {env : String → ℕ} {ns : List Node} {Q : (String → List ℕ) → Prop}
    {Rh : SimMat (Wb C.D) (Jh C.D) (setting C.D)}
    (hr : KRep C F σ) (h1 : σ .one 0 = 1) (hR : SimAt C.D (σ .R) 0 Rh)
    (hv : ZeroAt C.D (σ .Vr) (KB.Vr.len C.D C.κ))
    (hz : ZeroAt C.D (σ .Gt) (KB.Gt.len C.D C.κ))
    (k : ∀ G, VDone C F σ (fun f ↦ VAt C.D f 0 (vOne Rh)) G → KEx C A kA a s ns env G Q) :
    KEx C A kA a s (.loop "c" (oc C "C2") (vInitCopy C) :: vInitSub C :: ns) env F Q := by
  refine kx_node (vDiag_init hr h1) ?_
  rintro F₁ ⟨τ, hτ, hu, hk, hd⟩
  have hb : 0 + nR C.D ≤ KB.Vr.len C.D C.κ := by
    rw [Nat.zero_add]
    exact nR_le_nV.trans nV_le_stack
  refine v_out (ko_RSub (b0 := .Vr) (b1 := .R) (bo := .Vr) (o0 := 0) (o1 := 0) (oo := 0)
    (n := nR C.D) (τ .Vr) (τ .R) hτ (by simp only [List.map_cons, List.map_nil, Size.eval,
      oe_nL, oe_C2, oe_N, oe_K, nR]) (by rw [Nat.zero_mul]; rfl) hb
    (by rw [Nat.zero_mul]; rfl) (by rw [Nat.zero_add]; exact le_rfl)
    (by rw [Nat.zero_mul]; rfl) hb (fun _ _ ↦ by rw [Nat.zero_add])
    (fun _ _ ↦ by rw [Nat.zero_add])) fun G ρ hρ hu' hk' he ↦ ?_
  refine k G ⟨ρ, hρ, hu.trans hu', ?_, ?_, ?_⟩
  · intro b h
    have hne : b ≠ .Vr := fun e ↦ h (e.symm ▸ List.mem_cons_self)
    rw [hk' _ hne, hk _ hne]
  · rw [hk' _ (by decide), hk _ (by decide)]
    intro r hr'
    exact hz _ (by simp only [KB.len, M4, C2] at hr' ⊢; omega)
  · rw [he, hk .R (by decide)]
    exact vAt_vOne (fun _ h ↦ hv _ (h.trans_le nV_le_stack)) hd hR

/-- A single new block of the stack, with all earlier blocks preserved. -/
def VAdded (D : Dims) (dst : ℕ) (f : ℕ → Rg D) (V : VMat (Wb D) (Jh D) (setting D))
    (g : ℕ → Rg D) : Prop :=
  (∀ r < dst, g r = f r) ∧ VAt D g dst V

/-- One application of the subcircuit `VPK⟨t,j⟩`. -/
theorem vBody_run (env : String → ℕ)
    (t : Fin (setting C.D).b) (j : Fin (setting C.D).E.W)
    (hj : 2 ^ t.val + j.val < 2 ^ C.D.b)
    {mpk : MPKt C.D C.κ} {V : VMat (Wb C.D) (Jh C.D) (setting C.D)}
    (hr : KRep C F σ) (h1 : σ .one 0 = 1) (hm : ListAt C.D (σ .mpk) (mpkList mpk))
    (hz : VZeroRow C.D (σ .Gt)) (hv : VAt C.D (σ .Vr) (j.val * nV C.D) V) :
    ∃ G, Node.run (rcircuit C A kA a) kA HB (.seq (vBody C))
        (bindVar (bindVar env "t" t) "j" j) (Eg C F ++ s.prefixed ap) =
          pure (Eg C G ++ s.prefixed ap) ∧
      VDone C F σ (VAdded C.D ((2 ^ t.val + j.val) * nV C.D) (σ .Vr)
        (vStep (h1Of mpk) j ((helperMap C.D).fwd t) V)) G := by
  let src := j.val * nV C.D
  let dst := (2 ^ t.val + j.val) * nV C.D
  have hb : C2 C.D * C2 C.D = G4 C.D := by simp only [C2, G4]; ring
  have hc : 2 * C2 C.D = M4 C.D := by simp only [C2, M4]; ring
  refine kx_seq ?_
  rw [vBody]
  refine v_out (ko_Aut (b0 := .mpk) (bo := .ck) (o0 := vHo C.D t) (oo := 0)
    (n := C2 C.D) (W := 2 ^ C.D.b) (j := j.val) (neg := 0)
    (fun r ↦ σ .mpk (vHo C.D t + r)) hr
    (by simp only [List.map_cons, List.map_nil, Size.eval, oe_C2, oe_N, oe_K, oe_W,
      bindVar, ite_true])
    (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, oe_N,
      oe_oH, oe_M4, bindVar, show ("t" : String) ≠ "j" by decide, ite_false, ite_true, vHo])
    (vHo_le t.isLt _) (by rw [Nat.zero_mul]; rfl) (by rw [Nat.zero_add]; exact le_rfl)
    (fun _ _ ↦ rfl)) fun F₁ σ₁ r₁ u₁ k₁ hck ↦ ?_
  refine v_out (ko_copy (b0 := .ck) (bo := .Gt) (o0 := 0) (oo := 0) (n := C2 C.D) r₁
    (by sze) (by rw [Nat.zero_mul]; rfl) (by rw [Nat.zero_add]; exact le_rfl)
    (by rw [Nat.zero_mul]; rfl) (by simp only [KB.len, C2, M4]; omega))
    fun F₂ σ₂ r₂ u₂ k₂ hgt ↦ ?_
  have hz₂ : VZeroRow C.D (σ₂ .Gt) := by
    intro r h
    rw [hgt, upd_out _ _ (Or.inr (by omega)), k₁ .Gt (by decide)]
    exact hz r h
  have hy (c : Col C.D.K) : σ₂ .Gt (colIdx c) =
      ((setting C.D).E.σ ((setting C.D).idx j) ∘ h1Of mpk ((helperMap C.D).fwd t)) c := by
    rw [hgt, upd_all _ _ _ (colIdx_lt c), Nat.zero_add, hck, upd_all _ _ _ (colIdx_lt c)]
    exact vAut_col hm t j c
  refine v_out (ko_GInvT (b0 := .Gt) (bo := .VY) (o0 := 0) (oo := 0) (n := C2 C.D)
    (σ₂ .Gt) r₂ (by pse) (by rw [Nat.zero_mul]; rfl)
    (by rw [Nat.zero_add, hc]; exact le_rfl) (by rw [Nat.zero_mul]; rfl)
    (by rw [Nat.zero_add]; exact hb.le) (fun _ _ ↦ by rw [Nat.zero_add]))
    fun F₃ σ₃ r₃ u₃ k₃ hgy ↦ ?_
  have hg (c x : Col C.D.K) : σ₃ .VY (colIdx c * C2 C.D + colIdx x) =
      ginvTop (S := setting C.D)
        ((setting C.D).E.σ ((setting C.D).idx j) ∘ h1Of mpk ((helperMap C.D).fwd t)) x c := by
    have hlt := mul_add_lt_mul (colIdx_lt c) (colIdx_lt x)
    rw [hgy, upd_all _ _ _ hlt]
    exact v_ginv_top hy hz₂ c x
  refine v_out (ko_MatMulT (b0 := .Vr) (b1 := .VY) (bo := .Vr) (o0 := src) (o1 := 0)
    (oo := dst) (mm := nLp C.D) (n := C2 C.D) (p := C2 C.D) r₃
    (by simp only [List.map_cons, List.map_nil, Size.eval, oe_nLp, oe_C2, oe_N, oe_K])
    (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, oe_N,
      oe_nV, bindVar, ite_true, src]) (mul_add_le_mul (show j.val < 2 ^ C.D.b from j.isLt))
    (by rw [Nat.zero_mul]; rfl) (by rw [Nat.zero_add]; exact hb.le)
    (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, oe_N,
      oe_nV, bindVar, show ("t" : String) ≠ "j" by decide, ite_false, ite_true, dst])
    (mul_add_le_mul hj)) fun F₄ σ₄ r₄ u₄ k₄ hvr ↦ ?_
  have h₁ : σ₄ .one 0 = 1 := by
    rw [k₄ _ (by decide), k₃ _ (by decide), k₂ _ (by decide), k₁ _ (by decide), h1]
  refine kx_node (vDiag_sub env t j hj r₄ h₁) ?_
  rintro F₅ ⟨σ₅, r₅, u₅, k₅, hd⟩
  refine kx_nil ⟨σ₅, r₅, (((u₁.trans u₂).trans u₃).trans u₄).trans u₅, ?_, ?_, ?_, ?_⟩
  · intro b hb'
    simp only [vW, List.mem_cons, not_or] at hb'
    rw [k₅ b hb'.1, k₄ b hb'.1, k₃ b hb'.2.2.2.1, k₂ b hb'.2.2.1, k₁ b hb'.2.1]
  · rw [k₅ .Gt (by decide), k₄ .Gt (by decide), k₃ .Gt (by decide)]
    exact hz₂
  · intro r hr'
    rw [vDiag_before hd (hr'.trans_le (Nat.le_add_right _ _)), hvr,
      upd_out _ _ (Or.inl hr'), k₃ .Vr (by decide), k₂ .Vr (by decide), k₁ .Vr (by decide)]
  · refine vAt_vStep hv hg ?_ hd
    intro r hr'
    rw [hvr, upd_in _ _ hr', k₃ .Vr (by decide), k₂ .Vr (by decide), k₁ .Vr (by decide)]
    simp only [Nat.zero_add, src]

end AdvancedCryptography.ExpLUT.Red.Key
