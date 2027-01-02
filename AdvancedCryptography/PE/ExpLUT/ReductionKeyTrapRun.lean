import PE.ExpLUT.ReductionKeyTrapCircuit
import PE.ExpLUT.ReductionKeyVIdx
import PE.ExpLUT.RunKeyGenC1
import PE.ExpLUT.RunKeyGenC2Math

/-!
# Executing the ring part of the preimage circuit

The ring computations are deterministic. We track their action on functions of ring elements
and retain the unchanged non-ring buffers. The semantics quantifies over every store represented
by the input functions and every adversary circuit.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Trap

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

abbrev Registers (D : Dims) := KB → ℕ → Rg D

def Step (C : Consts) (n : Node) (env : String → ℕ) (σ τ : Registers C.D) : Prop :=
  ∀ A kA a s F, KRep C F σ → KOut C A kA a s n env F τ

def Runs (C : Consts) (ns : List Node) (env : String → ℕ) (σ τ : Registers C.D) : Prop :=
  ∀ A kA a s F, KRep C F σ → KEx C A kA a s ns env F fun F' ↦
    KRep C F' τ ∧ ∀ x, (∀ b : KB, b.name ≠ x) → F' x = F x

def Keeps {D : Dims} (ws : List KB) (σ τ : Registers D) : Prop :=
  ∀ b ∉ ws, τ b = σ b

abbrev wrReg {D : Dims} (σ : Registers D) (b : KB) (o n : ℕ) (g : ℕ → Rg D) : Registers D :=
  Function.update σ b (upd (σ b) o n g)

variable {C : Consts} {env : String → ℕ} {σ τ υ : Registers C.D}
  {n : Node} {ns ns' : List Node}

theorem Runs.nil : Runs C [] env σ σ :=
  fun _ _ _ _ _ h ↦ kx_nil ⟨h, fun _ _ ↦ rfl⟩

theorem Step.cons (h : Step C n env σ τ) (k : Runs C ns env τ υ) :
    Runs C (n :: ns) env σ υ := by
  intro A kA a s F hr
  refine kx_out (h A kA a s F hr) fun F' hr' hu ↦ ?_
  obtain ⟨F'', e, r, u⟩ := k A kA a s F' hr'
  exact ⟨F'', e, r, fun x hx ↦ (u x hx).trans (hu x hx)⟩

theorem Runs.append (h : Runs C ns env σ τ) (k : Runs C ns' env τ υ) :
    Runs C (ns ++ ns') env σ υ := by
  intro A kA a s F hr
  obtain ⟨F', e, r, u⟩ := h A kA a s F hr
  obtain ⟨F'', e', r', u'⟩ := k A kA a s F' r
  exact ⟨F'', by rw [Node.runAll_append, e, pure_bind, e'], r',
    fun x hx ↦ (u' x hx).trans (u x hx)⟩

theorem Runs.seq (h : Runs C ns env σ τ) : Step C (.seq ns) env σ τ :=
  fun A kA a s F hr ↦ kx_seq (h A kA a s F hr)

theorem Step.congr (h : Step C n env σ τ)
    (he : ∀ b r, r < b.len C.D C.κ → τ b r = υ b r) : Step C n env σ υ := by
  intro A kA a s F hr
  obtain ⟨F', e, r, u⟩ := h A kA a s F hr
  exact ⟨F', e, krep_congr r he, u⟩

theorem Runs.congr (h : Runs C ns env σ τ)
    (he : ∀ b r, r < b.len C.D C.κ → τ b r = υ b r) : Runs C ns env σ υ := by
  intro A kA a s F hr
  obtain ⟨F', e, r, u⟩ := h A kA a s F hr
  exact ⟨F', e, krep_congr r he, u⟩

theorem Step.replace {b : KB} {f g : ℕ → Rg C.D}
    (h : Step C n env σ (Function.update τ b f))
    (he : ∀ r < b.len C.D C.κ, f r = g r) : Step C n env σ (Function.update τ b g) := by
  apply h.congr
  intro c r hr
  by_cases hcb : c = b
  · subst hcb
    simp only [Function.update_self]
    exact he r hr
  · rw [Function.update_of_ne hcb, Function.update_of_ne hcb]

theorem Step.full {b : KB} {m : ℕ} {f g : ℕ → Rg C.D}
    (h : Step C n env σ (wrReg σ b 0 m f)) (hm : m = b.len C.D C.κ)
    (he : ∀ r < m, f r = g r) : Step C n env σ (Function.update σ b g) := by
  refine h.replace fun r hr ↦ ?_
  rw [← hm] at hr
  rw [upd_all _ _ _ hr, he r hr]

/-- Loop with an invariant on the intermediate functions, independent of the represented store. -/
theorem stepLoop {i : String} {sz : Size} {body : Node} {m : ℕ}
    (hs : ∀ kA, sz.eval kA env = m) (I : ℕ → Registers C.D → Prop)
    (h0 : I 0 σ)
    (hstep : ∀ j < m, ∀ τ, I j τ → ∃ υ, Step C body (bindVar env i j) τ υ ∧ I (j + 1) υ) :
    ∃ τ, Step C (.loop i sz body) env σ τ ∧ I m τ := by
  let R (j : ℕ) (τ : Registers C.D) : Prop := ∀ A kA a (s : Store) F, KRep C F σ → ∃ F',
    (List.range j).foldlM (fun s l ↦ Node.run (rcircuit C A kA a) kA HB body (bindVar env i l) s)
      (Eg C F ++ s.prefixed ap) = pure (Eg C F' ++ s.prefixed ap) ∧
    KRep C F' τ ∧ ∀ x, (∀ b : KB, b.name ≠ x) → F' x = F x
  have aux : ∀ j ≤ m, ∃ τ, R j τ ∧ I j τ := by
    intro j
    induction j with
    | zero =>
      exact fun _ ↦ ⟨σ, fun _ _ _ _ F h ↦ ⟨F, by simp, h, fun _ _ ↦ rfl⟩, h0⟩
    | succ j ih =>
      intro hj
      obtain ⟨τ, r, t⟩ := ih (by omega)
      obtain ⟨υ, h, u⟩ := hstep j hj τ t
      refine ⟨υ, ?_, u⟩
      intro A kA a s F hr
      obtain ⟨F', e, r', u'⟩ := r A kA a s F hr
      obtain ⟨F'', e', r'', u''⟩ := h A kA a s F' r'
      refine ⟨F'', ?_, r'', fun x hx ↦ (u'' x hx).trans (u' x hx)⟩
      rw [List.range_succ, List.foldlM_append, e, pure_bind, List.foldlM_cons, e',
        pure_bind, List.foldlM_nil]
  obtain ⟨τ, r, t⟩ := aux m le_rfl
  refine ⟨τ, ?_, t⟩
  intro A kA a s F hr
  unfold KOut
  rw [Node.run_loop, hs]
  exact r A kA a s F hr

/-! ### The one-column products and the other calls -/

variable {b0 b1 bo : KB} {i0 i1 io : Index} {o0 o1 oo m : ℕ} {ps : List Size} {sz : Size}

theorem stepCopy (hc : ∀ kA, sz.eval kA env = m * C.D.N)
    (h0 : ∀ kA, i0.eval kA env = o0 * C.D.N) (hb : o0 + m ≤ b0.len C.D C.κ)
    (ho : ∀ kA, io.eval kA env = oo * C.D.N) (hbo : oo + m ≤ bo.len C.D C.κ) :
    Step C (.copy ⟨bo.name, io⟩ ⟨b0.name, i0⟩ sz) env σ
      (wrReg σ bo oo m fun r ↦ σ b0 (o0 + r)) :=
  fun _ kA _ _ _ hr ↦ ko_copy hr (hc kA) (h0 kA) hb (ho kA) hbo

theorem stepAdd (hps : ∀ kA, ps.map (·.eval kA env) = [m, C.D.N, C.D.K])
    (h0 : ∀ kA, i0.eval kA env = o0 * C.D.N) (hb : o0 + m ≤ b0.len C.D C.κ)
    (h1 : ∀ kA, i1.eval kA env = o1 * C.D.N) (hb' : o1 + m ≤ b1.len C.D C.κ)
    (ho : ∀ kA, io.eval kA env = oo * C.D.N) (hbo : oo + m ≤ bo.len C.D C.κ) :
    Step C (.call ⟨RAdd, RAdd.tm⟩ ps [⟨b0.name, i0⟩, ⟨b1.name, i1⟩] [⟨bo.name, io⟩]) env σ
      (wrReg σ bo oo m fun r ↦ σ b0 (o0 + r) + σ b1 (o1 + r)) :=
  fun _ kA _ _ _ hr ↦ ko_RAdd _ _ hr (hps kA) (h0 kA) hb (h1 kA) hb' (ho kA) hbo
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem stepSub (hps : ∀ kA, ps.map (·.eval kA env) = [m, C.D.N, C.D.K])
    (h0 : ∀ kA, i0.eval kA env = o0 * C.D.N) (hb : o0 + m ≤ b0.len C.D C.κ)
    (h1 : ∀ kA, i1.eval kA env = o1 * C.D.N) (hb' : o1 + m ≤ b1.len C.D C.κ)
    (ho : ∀ kA, io.eval kA env = oo * C.D.N) (hbo : oo + m ≤ bo.len C.D C.κ) :
    Step C (.call ⟨RSub, RSub.tm⟩ ps [⟨b0.name, i0⟩, ⟨b1.name, i1⟩] [⟨bo.name, io⟩]) env σ
      (wrReg σ bo oo m fun r ↦ σ b0 (o0 + r) - σ b1 (o1 + r)) :=
  fun _ kA _ _ _ hr ↦ ko_RSub _ _ hr (hps kA) (h0 kA) hb (h1 kA) hb' (ho kA) hbo
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem stepAut {j : ℕ}
    (hps : ∀ kA, ps.map (·.eval kA env) = [m, C.D.N, C.D.K, 2 ^ C.D.b, j, 0])
    (h0 : ∀ kA, i0.eval kA env = o0 * C.D.N) (hb : o0 + m ≤ b0.len C.D C.κ)
    (ho : ∀ kA, io.eval kA env = 0 * C.D.N) (hbo : m = bo.len C.D C.κ) :
    Step C (.call ⟨Aut, Aut.tm⟩ ps [⟨b0.name, i0⟩] [⟨bo.name, io⟩]) env σ
      (Function.update σ bo fun r ↦ KGC1.sg C.D j (σ b0 (o0 + r))) := by
  refine Step.full (m := m) (f := fun r ↦
    sigmaE C.D.N C.D.K (2 ^ C.D.b) (expOf (2 ^ C.D.b) j 0) (σ b0 (o0 + r))) ?_ hbo
    (fun r _ ↦ by rw [expOf_zero])
  exact fun _ kA _ _ _ hr ↦ ko_Aut _ hr (hps kA) (h0 kA) hb (ho kA) (by omega) (fun _ _ ↦ rfl)

/-- A row dotted with one column. -/
def dot {D : Dims} (m : ℕ) (v : ℕ → Rg D) (x : ℕ → Rg D) (o : ℕ) : Rg D :=
  ∑ c ∈ Finset.range m, v c * x (o + c)

theorem vm_dot (D : Dims) (cs : List Bool) (m o : ℕ) (v x : ℕ → Rg D) :
    VecMat.meaning [m, 1, D.N, D.K]
        [rlist D.N D.K m (fun r ↦ v (0 + r)), rlist D.N D.K (m * 1) (fun r ↦ x (o + r))] cs =
      [rlist D.N D.K 1 (fun _ ↦ dot m v x o)] := by
  rw [meaning_VecMat D.K_pos]
  congr 1
  refine rlist_congr fun c hc ↦ ?_
  simp only [show c = 0 by omega, Nat.zero_add, Nat.mul_one, Nat.add_zero, dot]

theorem mm_dot (D : Dims) (m o0 o1 : ℕ) (v x : ℕ → Rg D) :
    mmF D m 1 (fun r ↦ v (o0 + r)) (fun r ↦ x (o1 + r)) =
      fun r ↦ dot m (fun c ↦ v (o0 + (r * m + c))) x o1 := by
  funext r
  simp only [mmF, Nat.div_one, Nat.mod_one, Nat.zero_mul, Nat.zero_add, dot]

theorem stepVM (hps : ∀ kA, ps.map (·.eval kA env) = [m, 1, C.D.N, C.D.K])
    (h0 : ∀ kA, i0.eval kA env = 0 * C.D.N) (hb : m ≤ b0.len C.D C.κ)
    (h1 : ∀ kA, i1.eval kA env = o1 * C.D.N) (hb' : o1 + m ≤ b1.len C.D C.κ)
    (ho : ∀ kA, io.eval kA env = oo * C.D.N) (hbo : oo + 1 ≤ bo.len C.D C.κ) :
    Step C (.call ⟨VecMat, VecMat.tm⟩ ps [⟨b0.name, i0⟩, ⟨b1.name, i1⟩] [⟨bo.name, io⟩]) env σ
      (wrReg σ bo oo 1 fun _ ↦ dot m (σ b0) (σ b1) o1) := by
  intro A kA a s F hr
  refine k_call2 (c0 := m) (c1 := m * 1) hr rfl rfl (by rw [hps]; rfl) (by rw [hps]; rfl)
    (by rw [hps]; rfl) (by rw [hps]; rfl) (fun _ ↦ rfl) (by rw [hps]; rfl) ?_
    (h0 kA) (by omega) (h1 kA) (by simpa using hb') (ho kA) hbo
  intro cs
  rw [hps]
  exact vm_dot C.D cs m o1 (σ b0) (σ b1)

theorem stepMM {l : ℕ}
    (hps : ∀ kA, ps.map (·.eval kA env) = [l, m, 1, C.D.N, C.D.K])
    (h0 : ∀ kA, i0.eval kA env = o0 * C.D.N) (hb : o0 + l * m ≤ b0.len C.D C.κ)
    (h1 : ∀ kA, i1.eval kA env = o1 * C.D.N) (hb' : o1 + m ≤ b1.len C.D C.κ)
    (ho : ∀ kA, io.eval kA env = oo * C.D.N) (hbo : oo + l ≤ bo.len C.D C.κ) :
    Step C (.call ⟨MatMulT, MatMulT.tm⟩ ps [⟨b0.name, i0⟩, ⟨b1.name, i1⟩] [⟨bo.name, io⟩])
      env σ (wrReg σ bo oo l fun r ↦ dot m (fun c ↦ σ b0 (o0 + (r * m + c))) (σ b1) o1) := by
  intro A kA a s F hr
  have h := ko_MatMulT (A := A) (a := a) (s := s) (b0 := b0) (b1 := b1) (bo := bo)
    hr (hps kA) (h0 kA) hb (h1 kA) (by simpa using hb') (ho kA) (by simpa using hbo)
  rw [Nat.mul_one, mm_dot] at h
  exact h

theorem stepRot {t neg : ℕ}
    (hps : ∀ kA, ps.map (·.eval kA env) = [m, C.D.N, C.D.K, t, neg])
    (h0 : ∀ kA, i0.eval kA env = 0 * C.D.N) (hb : m ≤ b0.len C.D C.κ)
    (ho : ∀ kA, io.eval kA env = 0 * C.D.N) (hbo : m = bo.len C.D C.κ) :
    Step C (.call ⟨RotBlocks, RotBlocks.tm⟩ ps [⟨b0.name, i0⟩] [⟨bo.name, io⟩]) env σ
      (Function.update σ bo fun i ↦ σ b0 ((i + m - expOf m t neg % m) % m)) := by
  refine Step.full (m := m) (f := fun i ↦ σ b0 ((i + m - expOf m t neg % m) % m)) ?_ hbo
    (fun _ _ ↦ rfl)
  intro A kA a s F hr
  refine k_call1 (c0 := m) hr rfl rfl (by rw [hps]; rfl) (by rw [hps]; rfl)
    (fun _ ↦ rfl) (by rw [hps]; rfl) ?_ (h0 kA) (by omega) (ho kA) (by omega)
  intro cs
  rw [hps]
  simp only [Nat.zero_add]
  exact meaning_RotBlocks cs m t neg _

theorem stepDigits
    (hps : ∀ kA, ps.map (·.eval kA env) = [m, C.D.N, C.D.K])
    (h0 : ∀ kA, i0.eval kA env = 0 * C.D.N) (hb : m ≤ b0.len C.D C.κ)
    (ho : ∀ kA, io.eval kA env = 0 * C.D.N) (hbo : m * C.D.K = bo.len C.D C.κ) :
    Step C (.call ⟨GDec, GDec.tm⟩ ps [⟨b0.name, i0⟩] [⟨bo.name, io⟩]) env σ
      (Function.update σ bo fun r ↦ binaryDigit (σ b0 (r / C.D.K)) (r % C.D.K)) := by
  refine Step.full (m := m * C.D.K)
    (f := fun r ↦ binaryDigit (σ b0 (r / C.D.K)) (r % C.D.K)) ?_ hbo (fun _ _ ↦ rfl)
  intro A kA a s F hr
  refine k_call1 (c0 := m) hr rfl rfl (by rw [hps]; rfl) (by rw [hps]; rfl)
    (fun _ ↦ rfl) (by rw [hps]; rfl) ?_ (h0 kA) (by omega) (ho kA) (by omega)
  intro cs
  rw [hps]
  simp only [Nat.zero_add]
  exact meaning_GDec C.D.K_pos cs m _

end AdvancedCryptography.ExpLUT.Red.Key.Trap
