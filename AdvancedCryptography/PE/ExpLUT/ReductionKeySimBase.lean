import PE.ExpLUT.ReductionKeySimNodes
import PE.ExpLUT.ReductionKeyVIdx

/-!
# Chaining the simulated evaluation on the key buffers

`Run` quantifies over the host circuit and all stores representing the given ring buffers.
The contents outside these buffers agree with the initial contents `F₀`. These are the
read-only bits used by `MonoMul`, `LutCoefs` and `Mask`.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Sim

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

/-- The contents of the key buffers, in ring elements. -/
abbrev Mem (D : Dims) := KB → ℕ → Rg D

/-- The ring buffers outside the write set have not changed. -/
def Frame {D : Dims} (σ τ : Mem D) (ws : List KB) : Prop := ∀ b ∉ ws, τ b = σ b

section Frames

variable {D : Dims} {σ τ ρ : Mem D} {ws vs : List KB}

theorem Frame.refl : Frame σ σ ws := fun _ _ ↦ rfl

theorem Frame.trans (h : Frame σ τ ws) (k : Frame τ ρ ws) : Frame σ ρ ws :=
  fun b hb ↦ (k b hb).trans (h b hb)

theorem Frame.weaken (h : Frame σ τ ws) (hk : ∀ b ∈ ws, b ∈ vs) : Frame σ τ vs :=
  fun b hb ↦ h b fun h' ↦ hb (hk b h')

theorem Frame.write (h : Frame σ τ ws) {b : KB} (hb : b ∈ ws) (f : ℕ → Rg D) :
    Frame σ (Function.update τ b f) ws := by
  intro c hc
  rw [Function.update_of_ne (show c ≠ b from fun e ↦ hc (e.symm ▸ hb)), h c hc]

end Frames

/-- Run one node and test a postcondition on the ring buffers. -/
def Run (C : Consts) (F₀ : String → List ℕ) (env : String → ℕ) (n : Node)
    (σ : Mem C.D) (Q : Mem C.D → Prop) : Prop :=
  ∀ (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store) (F : String → List ℕ),
    KRep C F σ → (∀ x, (∀ b : KB, b.name ≠ x) → F x = F₀ x) →
    ∃ τ, KOut C A kA a s n env F τ ∧ Q τ

abbrev Seq (C : Consts) (F₀ : String → List ℕ) (env : String → ℕ) (ns : List Node)
    (σ : Mem C.D) (Q : Mem C.D → Prop) : Prop := Run C F₀ env (.seq ns) σ Q

abbrev Step (C : Consts) (F₀ : String → List ℕ) (env : String → ℕ) (n : Node)
    (σ τ : Mem C.D) : Prop := Run C F₀ env n σ (Eq τ)

variable {C : Consts} {F₀ : String → List ℕ} {env : String → ℕ} {n : Node}
  {ns ms : List Node} {σ τ : Mem C.D} {Q T : Mem C.D → Prop}

theorem Step.of_out
    (h : ∀ A kA a s F, KRep C F σ → (∀ x, (∀ b : KB, b.name ≠ x) → F x = F₀ x) →
      KOut C A kA a s n env F τ) : Step C F₀ env n σ τ :=
  fun A kA a s F hr hu ↦ ⟨τ, h A kA a s F hr hu, rfl⟩

theorem Run.mono (h : Run C F₀ env n σ T) (k : ∀ τ, T τ → Q τ) : Run C F₀ env n σ Q := by
  intro A kA a s F hr hu
  obtain ⟨τ, hout, hτ⟩ := h A kA a s F hr hu
  exact ⟨τ, hout, k τ hτ⟩

theorem Step.then_run (h : Step C F₀ env n σ τ) (hτ : Q τ) : Run C F₀ env n σ Q :=
  Run.mono h (by rintro _ rfl; exact hτ)

theorem Seq.nil (h : Q σ) : Seq C F₀ env [] σ Q := by
  intro A kA a s F hr _
  exact ⟨σ, ⟨F, by rw [Node.run_seq, Node.runAll_nil], hr, fun _ _ ↦ rfl⟩, h⟩

theorem Seq.cons (h : Run C F₀ env n σ T) (k : ∀ τ, T τ → Seq C F₀ env ns τ Q) :
    Seq C F₀ env (n :: ns) σ Q := by
  intro A kA a s F hr hu
  obtain ⟨τ, ⟨F', h1, hr', hu'⟩, hτ⟩ := h A kA a s F hr hu
  obtain ⟨ρ, ⟨F'', h2, hr'', hu''⟩, hρ⟩ :=
    k τ hτ A kA a s F' hr' fun x hx ↦ (hu' x hx).trans (hu x hx)
  rw [Node.run_seq] at h2
  exact ⟨ρ, ⟨F'', by rw [Node.run_seq, Node.runAll_cons, h1, pure_bind, h2], hr'',
    fun x hx ↦ (hu'' x hx).trans (hu' x hx)⟩, hρ⟩

theorem Seq.step (h : Step C F₀ env n σ τ) (k : Seq C F₀ env ns τ Q) :
    Seq C F₀ env (n :: ns) σ Q :=
  Seq.cons h (by rintro _ rfl; exact k)

theorem Seq.append (h : Seq C F₀ env ms σ T) (k : ∀ τ, T τ → Seq C F₀ env ns τ Q) :
    Seq C F₀ env (ms ++ ns) σ Q := by
  intro A kA a s F hr hu
  obtain ⟨τ, ⟨F', h1, hr', hu'⟩, hτ⟩ := h A kA a s F hr hu
  obtain ⟨ρ, ⟨F'', h2, hr'', hu''⟩, hρ⟩ :=
    k τ hτ A kA a s F' hr' fun x hx ↦ (hu' x hx).trans (hu x hx)
  rw [Node.run_seq] at h1 h2
  exact ⟨ρ, ⟨F'', by rw [Node.run_seq, Node.runAll_append, h1, pure_bind, h2], hr'',
    fun x hx ↦ (hu'' x hx).trans (hu' x hx)⟩, hρ⟩

theorem Run.loop {i : String} {sz : Size} {m : ℕ} (I : ℕ → Mem C.D → Prop)
    (hsize : ∀ kA, sz.eval kA env = m) (h0 : I 0 σ)
    (hstep : ∀ j < m, ∀ τ, I j τ → Run C F₀ (bindVar env i j) n τ (I (j + 1))) :
    Run C F₀ env (.loop i sz n) σ (I m) := by
  intro A kA a s F hr hu
  let J (j : ℕ) (G : String → List ℕ) :=
    ∃ τ, KRep C G τ ∧ (∀ x, (∀ b : KB, b.name ≠ x) → G x = F x) ∧ I j τ
  have hJ : J 0 F := ⟨σ, hr, fun _ _ ↦ rfl, h0⟩
  have hr' := kx_loop (A := A) (kA := kA) (a := a) (s := s) (C := C)
    (i := i) (sz := sz) (env := env) (body := n) (I := J) hJ (by
      intro j hj G hG
      rw [hsize] at hj
      obtain ⟨τ, hrG, huG, hτ⟩ := hG
      obtain ⟨ρ, ⟨H, h1, hrH, huH⟩, hρ⟩ :=
        hstep j hj τ hτ A kA a s G hrG fun x hx ↦ (huG x hx).trans (hu x hx)
      exact ⟨H, h1, ρ, hrH, fun x hx ↦ (huH x hx).trans (huG x hx), hρ⟩)
  rw [hsize] at hr'
  obtain ⟨H, h1, ρ, hrH, huH, hρ⟩ := hr'
  exact ⟨ρ, ⟨H, h1, hrH, huH⟩, hρ⟩

/-- From a run on ring buffers to the actual store, including the write set and the fit. -/
theorem Seq.result {ws : List KB} {A : Implementation} {kA : ℕ} {a : Algorithm} {s : Store}
    (h : Seq C F₀ env ns σ (fun τ ↦ Frame σ τ ws ∧ Q τ))
    (hf : KFits C F₀) (hr : KRep C F₀ σ) :
    ∃ F' τ, Node.runAll (rcircuit C A kA a) kA HB ns env (Eg C F₀ ++ s.prefixed ap) =
      pure (Eg C F' ++ s.prefixed ap) ∧ KFits C F' ∧ KRep C F' τ ∧
      (∀ x ∉ ws.map KB.name, F' x = F₀ x) ∧ Q τ := by
  obtain ⟨τ, ⟨G, hrun, hrG, hu⟩, hframe, hτ⟩ := h A kA a s F₀ hr fun _ _ ↦ rfl
  rw [Node.run_seq] at hrun
  exact ⟨G, τ, hrun, krep_fits hf hrG hu, hrG, krep_except hr hrG hu hframe, hτ⟩

/-- The reset and accumulation stage of one simulation step. -/
def LutRun : Prop :=
  ∀ (C : Consts) (F₀ : String → List ℕ) (env : String → ℕ) (σ : Mem C.D)
    (P : AutPub (setting C.D)) (coef : ℕ → Rg C.D)
    (A : Matrix (Fin 2) (Col (setting C.D).τ) (Rg C.D))
    (h : AutData (setting C.D)) (Q : SimAut (Wb C.D) (Jh C.D) (setting C.D))
    (μ : Rg C.D) (Rc : SimMat (Wb C.D) (Jh C.D) (setting C.D)),
    F₀ "r.zbit" = [0] → (σ .e10 0 = 1 ∧ σ .e10 1 = 0) →
    (σ .e01 0 = 0 ∧ σ .e01 1 = 1) → ZeroAt C.D (σ .zero) (KB.zero.len C.D C.κ) →
    (∀ j < 2 ^ C.D.b, σ .coef j = coef j) →
    (∀ j < 2 ^ C.D.b, MatAtK C.D (σ .Ar) (j * M4 C.D) (roundsPK P A C.D.b j)) →
    (∀ j < 2 ^ C.D.b, SimAt C.D (σ .Rr) (j * nR C.D) (simRounds P A h Q μ Rc C.D.b j)) →
    Seq C F₀ env (lutSeg C) σ (fun τ ↦ Frame σ τ simW ∧
      MatAtK C.D (τ .Acur) 0 (lutPK P coef A) ∧ SimAt C.D (τ .R) 0 (simLut P coef A h Q μ Rc))

end AdvancedCryptography.ExpLUT.Red.Key.Sim

end
