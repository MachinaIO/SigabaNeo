import PE.ExpLUT.ReductionKeyVMath

/-!
# Diagonal loops of the key circuit

The same invariant applies to the copies that initialize the last rows of the first
block and to the subtractions in each subsequent block. Both loops leave all other
entries and every other buffer unchanged.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key

open SigabaNeo.Encode

open SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib Matrix
open Arch Dim Arch.EncRun Oracle

/-! ### Names for the nodes of `vSeg` -/

section Nodes

variable (C : Consts)

abbrev vRef (b : KB) : Ref := { buf := b.name }

abbrev vOffset (b : KB) (base : Size) : Ref :=
  { buf := b.name, idx := { base := .mul base (oc C "N") } }

abbrev vDiagRef (base : Size) : Ref :=
  { buf := KB.Vr.name, idx := {
      base := .mul base (oc C "N")
      terms := [("c", .mul (.add (oc C "C2") (.const 1)) (oc C "N"))] } }

abbrev vDst : Size := .mul (.add (.pow2 (.var "t")) (.var "j")) (oc C "nV")

abbrev vEta : Size :=
  .add (.mul (oc C "W") (oc C "mb"))
    (.mul (.add (.mul (.var "j") (oc C "J2")) (.mul (.const 2) (.var "t"))) (oc C "C2"))

abbrev vDiagBase : Size := .add (vDst C) (.mul (vEta C) (oc C "C2"))

def vInitCopy : Node :=
  .copy (vDiagRef C (oc C "nR")) (vRef .one) (oc C "N")

def vInitSub : Node :=
  .call ⟨RSub, RSub.tm⟩ [.mul (oc C "nL") (oc C "C2"), oc C "N", oc C "K"]
    [vRef .Vr, vRef .R] [vRef .Vr]

def vSub : Node :=
  .call ⟨RSub, RSub.tm⟩ [.const 1, oc C "N", oc C "K"]
    [vDiagRef C (vDiagBase C), vRef .one] [vDiagRef C (vDiagBase C)]

def vBody : List Node := [
  .call ⟨Aut, Aut.tm⟩ [oc C "C2", oc C "N", oc C "K", oc C "W", .var "j", .const 0]
    [vOffset C .mpk (.add (oc C "oH") (.mul (.mul (.const 2) (.var "t")) (oc C "M4")))]
    [vRef .ck],
  .copy (vRef .Gt) (vRef .ck) (.mul (oc C "C2") (oc C "N")),
  .call ⟨GInvT, GInvT.tm⟩ [oc C "C2", oc C "N", oc C "K"] [vRef .Gt] [vRef .VY],
  .call ⟨MatMulT, MatMulT.tm⟩ [oc C "nLp", oc C "C2", oc C "C2", oc C "N", oc C "K"]
    [vOffset C .Vr (.mul (.var "j") (oc C "nV")), vRef .VY] [vOffset C .Vr (vDst C)],
  .loop "c" (oc C "C2") (vSub C)]

def vRound : Node := .loop "j" (.pow2 (.var "t")) (.seq (vBody C))

theorem vSeg_eq : vSeg C = [
    .loop "c" (oc C "C2") (vInitCopy C), vInitSub C, .loop "t" (oc C "b") (vRound C)] := rfl

end Nodes

/-! ### One diagonal, one entry at a time -/

variable {C : Consts} {A : Implementation} {kA : ℕ} {a : Algorithm} {s : Store}
    {env : String → ℕ} {F : String → List ℕ} {σ : KB → ℕ → Rg C.D}

/-- The untouched buffers outside the ring representation. -/
def VOther (F G : String → List ℕ) : Prop :=
  ∀ x, (∀ b : KB, b.name ≠ x) → G x = F x

theorem VOther.trans {F G H : String → List ℕ} (h : VOther F G) (k : VOther G H) :
    VOther F H := fun x hx ↦ (k x hx).trans (h x hx)

/-- `kx_loop` with the evaluation of the bound made explicit. -/
theorem v_loop {v : String} {sz : Size} {n : ℕ} {body : Node}
    {I : ℕ → (String → List ℕ) → Prop} (hn : sz.eval kA env = n) (h0 : I 0 F)
    (hs : ∀ k < n, ∀ G, I k G →
      ∃ H, Node.run (rcircuit C A kA a) kA HB body (bindVar env v k) (Eg C G ++ s.prefixed ap) =
        pure (Eg C H ++ s.prefixed ap) ∧ I (k + 1) H) :
    ∃ G, Node.run (rcircuit C A kA a) kA HB (.loop v sz body) env (Eg C F ++ s.prefixed ap) =
      pure (Eg C G ++ s.prefixed ap) ∧ I n G := by
  have h := kx_loop (C := C) (A := A) (kA := kA) (a := a) (s := s) (i := v)
    (sz := sz) (body := body) (env := env) (I := I) h0 (by rw [hn]; exact hs)
  rw [hn] at h
  exact h

def VDiagDone (C : Consts) (F : String → List ℕ) (σ : KB → ℕ → Rg C.D)
    (o : ℕ) (φ : Rg C.D → Rg C.D) (n : ℕ) (G : String → List ℕ) : Prop :=
  ∃ τ, KRep C G τ ∧ VOther F G ∧ (∀ b, b ≠ .Vr → τ b = σ b) ∧ VDiag C.D o n φ (σ .Vr) (τ .Vr)

def VDiagAction (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store)
    (body : Node) (env : String → ℕ) (F : String → List ℕ) (σ : KB → ℕ → Rg C.D)
    (p : ℕ) (φ : Rg C.D → Rg C.D) : Prop :=
  ∃ f, KOut C A kA a s body env F (Function.update σ .Vr f) ∧ f p = φ (σ .Vr p) ∧
    ∀ r, r ≠ p → f r = σ .Vr r

theorem vDiag_write {body : Node} {p : ℕ} {φ : Rg C.D → Rg C.D} {g : ℕ → Rg C.D}
    (h : KOut C A kA a s body env F (Function.update σ .Vr (upd (σ .Vr) p 1 g)))
    (he : g 0 = φ (σ .Vr p)) : VDiagAction C A kA a s body env F σ p φ := by
  refine ⟨_, h, ?_, fun r hr ↦ upd_out _ _ (by omega)⟩
  rw [upd_at le_rfl (by omega), Nat.sub_self, he]

theorem vDiag_loop {body : Node} {o : ℕ} {φ : Rg C.D → Rg C.D}
    (hr : KRep C F σ) (h1 : σ .one 0 = 1)
    (hs : ∀ i < C2 C.D, ∀ G τ, KRep C G τ → τ .one 0 = 1 →
      VDiagAction C A kA a s body (bindVar env "c" i) G τ (o + i * (C2 C.D + 1)) φ) :
    ∃ G, Node.run (rcircuit C A kA a) kA HB (.loop "c" (oc C "C2") body) env
        (Eg C F ++ s.prefixed ap) = pure (Eg C G ++ s.prefixed ap) ∧
      VDiagDone C F σ o φ (C2 C.D) G := by
  refine v_loop (I := VDiagDone C F σ o φ) (by sze)
    ⟨σ, hr, fun _ _ ↦ rfl, fun _ _ ↦ rfl, vDiag_zero⟩ ?_
  rintro i hi G ⟨τ, hτ, hu, hk, hd⟩
  obtain ⟨g, ⟨H, he, hr', hu'⟩, hg, ho⟩ :=
    hs i hi G τ hτ (by rw [hk .one (by decide), h1])
  refine ⟨H, he, _, hr', hu.trans hu', ?_, ?_⟩
  · intro b hb
    rw [Function.update_of_ne hb, hk b hb]
  · rw [Function.update_self]
    exact vDiag_succ hd hg ho

/-! ### The two instances -/

theorem vDiag_init (hr : KRep C F σ) (h1 : σ .one 0 = 1) :
    ∃ G, Node.run (rcircuit C A kA a) kA HB (.loop "c" (oc C "C2") (vInitCopy C)) env
        (Eg C F ++ s.prefixed ap) = pure (Eg C G ++ s.prefixed ap) ∧
      VDiagDone C F σ (nR C.D) (fun _ ↦ 1) (C2 C.D) G := by
  refine vDiag_loop hr h1 ?_
  intro i hi G τ hτ hτ1
  have hb := vDiag_lt (o := 0) (a := nL C.D) hi (Nat.add_lt_add_left hi _)
  rw [Nat.zero_add, Nat.zero_add] at hb
  have hpos : nR C.D + i * (C2 C.D + 1) + 1 ≤ KB.Vr.len C.D C.κ :=
    hb.trans_le nV_le_stack
  refine vDiag_write (ko_copy (b0 := .one) (bo := .Vr) (o0 := 0) (n := 1) hτ
    (by sze; rw [Nat.one_mul]) (by rw [Nat.zero_mul]; rfl) le_rfl ?_ hpos) hτ1
  simp only [Index.eval, Size.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    oe_nR, oe_N, oe_C2, bindVar, ite_true]
  ring

theorem vDiag_sub_index (C : Consts) (env : String → ℕ) (kA : ℕ)
    (t : Fin (setting C.D).b) (j : Fin (setting C.D).E.W) (i : ℕ) :
    (vDiagRef C (vDiagBase C)).idx.eval kA
      (bindVar (bindVar (bindVar env "t" t) "j" j) "c" i) =
      ((2 ^ t.val + j.val) * nV C.D + ηRow C.D j ((helperMap C.D).fwd t) * C2 C.D +
        i * (C2 C.D + 1)) * C.D.N := by
  simp only [Index.eval, Size.eval, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, oe_nV, oe_N, oe_W, oe_mb, oe_J2, oe_C2, bindVar,
    show ("t" : String) ≠ "c" by decide, show ("t" : String) ≠ "j" by decide,
    show ("j" : String) ≠ "c" by decide, ite_true, ite_false, ηRow, jIdx, helperMap, Fin.val_zero]
  ring

theorem vDiag_sub (env : String → ℕ)
    (t : Fin (setting C.D).b) (j : Fin (setting C.D).E.W)
    (hj : 2 ^ t.val + j.val < 2 ^ C.D.b) (hr : KRep C F σ) (h1 : σ .one 0 = 1) :
    ∃ G, Node.run (rcircuit C A kA a) kA HB (.loop "c" (oc C "C2") (vSub C))
        (bindVar (bindVar env "t" t) "j" j) (Eg C F ++ s.prefixed ap) =
          pure (Eg C G ++ s.prefixed ap) ∧
      VDiagDone C F σ ((2 ^ t.val + j.val) * nV C.D + ηRow C.D j ((helperMap C.D).fwd t) * C2 C.D)
        (· - 1) (C2 C.D) G := by
  refine vDiag_loop hr h1 ?_
  intro i hi G τ hτ hτ1
  let off := (2 ^ t.val + j.val) * nV C.D
  let pos := off + ηRow C.D j ((helperMap C.D).fwd t) * C2 C.D + i * (C2 C.D + 1)
  have hb := vDiag_lt (o := off) hi
    ((ηRow_lt j ((helperMap C.D).fwd t) hi).trans_le (Nat.le_add_right _ _))
  have hpos : pos + 1 ≤ KB.Vr.len C.D C.κ := hb.trans_le (mul_add_le_mul hj)
  have he := vDiag_sub_index C env kA t j i
  refine vDiag_write (ko_RSub (b0 := .Vr) (b1 := .one) (bo := .Vr) (o1 := 0) (n := 1)
    (fun r ↦ τ .Vr (pos + r)) (fun r ↦ τ .one (0 + r)) hτ (by pse) he hpos
    (by rw [Nat.zero_mul]; rfl) le_rfl he hpos (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)) ?_
  simp only [Nat.add_zero, hτ1, pos, off]

end AdvancedCryptography.ExpLUT.Red.Key
