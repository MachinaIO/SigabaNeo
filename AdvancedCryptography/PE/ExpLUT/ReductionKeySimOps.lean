import PE.ExpLUT.ReductionKeySimBase

/-!
# The ring operations of the simulated evaluation

One `Step` per instruction, with offsets measured in ring elements. The postconditions expose
the same updates as the individual Component lemmas. `GAt` describes a transposed gadget inverse.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Sim

open SigabaNeo.Encode

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

variable {D : Dims} {C : Consts} {F₀ : String → List ℕ} {env : String → ℕ} {σ : Mem C.D}
  {x y dst : KB} {ix iy io : Index} {ox oy oo m n p : ℕ} {sm sn sp : Size}

macro "simIx" : tactic => `(tactic|
  (simp only [Index.eval, origin, addr, block, atBase, pairIdx, helper, fwd, invK, expT, nextBlock,
    betaBase, etaBase, etaRow, simBase, z, Size.eval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, oe_N, oe_kk, oe_b, oe_K, oe_W, oe_oA0, oe_oAin, oe_oAaut, oe_oa, oe_oH, oe_ccb,
    oe_ch, oe_mb, oe_C2, oe_M4, oe_G4, oe_J2, oe_CD, oe_AD, oe_nR, oe_nL, oe_nP, oe_oR0,
    oe_oIn, oe_oAu, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one]) <;> try ring)

/-- An update of a single buffer, retaining all untouched entries. -/
def write (σ : Mem D) (b : KB) (o n : ℕ) (g : ℕ → Rg D) : Mem D :=
  Function.update σ b (upd (σ b) o n g)

theorem write_eq (σ : Mem D) (b : KB) (o n : ℕ) (g : ℕ → Rg D) :
    write σ b o n g b = upd (σ b) o n g := Function.update_self ..

theorem write_ne {b b' : KB} {τ : Mem D} {o n : ℕ} {g : ℕ → Rg D} (h : b' ≠ b) :
    write τ b o n g b' = τ b' := Function.update_of_ne h _ _

theorem Frame.put {σ τ : Mem D} {ws : List KB} (h : Frame σ τ ws) {b : KB} (hb : b ∈ ws)
    {o n : ℕ} {g : ℕ → Rg D} : Frame σ (Sim.write τ b o n g) ws :=
  h.write hb _

theorem stepCopy (hc : ∀ k, sn.eval k env = n * C.D.N)
    (hi : ∀ k, ix.eval k env = ox * C.D.N) (hx : ox + n ≤ x.len C.D C.κ)
    (ho : ∀ k, io.eval k env = oo * C.D.N) (hd : oo + n ≤ dst.len C.D C.κ) :
    Step C F₀ env (.copy (refK dst io) (refK x ix) sn) σ
      (write σ dst oo n fun q ↦ σ x (ox + q)) := by
  apply Step.of_out
  intro A k a s F hr _
  exact ko_copy (b0 := x) (bo := dst) (n := n) hr (hc k) (hi k) hx (ho k) hd

theorem stepGI (hx : M4 C.D ≤ x.len C.D C.κ) (hd : G4 C.D ≤ dst.len C.D C.κ) :
    Step C F₀ env (gi C x dst) σ (write σ dst 0 (G4 C.D) (ginvF C.D (σ x))) := by
  apply Step.of_out
  intro A k a s F hr _
  have h₁ : 2 * C2 C.D = M4 C.D := by simp only [C2, M4]; ring
  have h₂ : C2 C.D * (2 * C.D.K) = G4 C.D := by simp only [C2, G4]; ring
  have h := ko_GInvT (A := A) (kA := k) (a := a) (s := s) (env := env) (b0 := x) (bo := dst)
    (ps := [z C "C2", z C "N", z C "K"]) (n := C2 C.D) (i0 := origin) (io := origin)
    (o0 := 0) (oo := 0) (σ x) hr (by simIx) (by simIx) (by rw [zero_add, h₁]; exact hx)
    (by simIx) (by rw [zero_add, h₂]; exact hd) (fun r _ ↦ by rw [zero_add])
  rw [h₂] at h
  exact h

theorem stepMM (hm : ∀ k, sm.eval k env = m) (hn : ∀ k, sn.eval k env = n)
    (hp : ∀ k, sp.eval k env = p)
    (hi : ∀ k, ix.eval k env = ox * C.D.N) (hx : ox + m * n ≤ x.len C.D C.κ)
    (hj : ∀ k, iy.eval k env = oy * C.D.N) (hy : oy + p * n ≤ y.len C.D C.κ)
    (ho : ∀ k, io.eval k env = oo * C.D.N) (hd : oo + m * p ≤ dst.len C.D C.κ) :
    Step C F₀ env (mm C sm sn sp (refK x ix) (refK y iy) (refK dst io)) σ
      (write σ dst oo (m * p) (mmF C.D n p (fun r ↦ σ x (ox + r)) (fun r ↦ σ y (oy + r)))) := by
  apply Step.of_out
  intro A k a s F hr _
  exact ko_MatMulT (b0 := x) (b1 := y) (bo := dst) (mm := m) (n := n) (p := p)
    (ps := [sm, sn, sp, z C "N", z C "K"]) hr (by
      simp only [List.map_cons, List.map_nil, hm, hn, hp, z, Size.eval, oe_N, oe_K])
    (hi k) hx (hj k) hy (ho k) hd

theorem stepMatProd (hm : ∀ k, sm.eval k env = m)
    (hi : ∀ k, ix.eval k env = ox * C.D.N) (hx : ox + m * C2 C.D ≤ x.len C.D C.κ)
    (hy : G4 C.D ≤ y.len C.D C.κ)
    (ho : ∀ k, io.eval k env = oo * C.D.N) (hd : oo + m * C2 C.D ≤ dst.len C.D C.κ) :
    Step C F₀ env (matProd C sm (refK x ix) (refK y) (refK dst io)) σ
      (write σ dst oo (m * C2 C.D)
        (mmF C.D (C2 C.D) (C2 C.D) (fun r ↦ σ x (ox + r)) (σ y))) := by
  have h := stepMM (F₀ := F₀) (σ := σ) (x := x) (y := y) (dst := dst) (m := m)
    (n := C2 C.D) (p := C2 C.D) (sn := z C "C2") (sp := z C "C2")
    (iy := origin) (oy := 0) hm (by intro; simIx) (by intro; simIx) hi hx (by intro; simIx)
    (by rw [zero_add, show C2 C.D * C2 C.D = G4 C.D by simp only [G4, C2]; ring]; exact hy) ho hd
  simp only [zero_add] at h
  exact h

theorem stepAccum (hn : ∀ k, sn.eval k env = n)
    (hi : ∀ k, ix.eval k env = ox * C.D.N) (hx : ox + n ≤ x.len C.D C.κ)
    (hj : ∀ k, iy.eval k env = oy * C.D.N) (hy : oy + n ≤ y.len C.D C.κ) :
    Step C F₀ env (accum C sn (refK x ix) (refK y iy)) σ
      (write σ x ox n fun r ↦ σ x (ox + r) + σ y (oy + r)) := by
  apply Step.of_out
  intro A k a s F hr _
  exact ko_RAdd (b0 := x) (b1 := y) (bo := x) (n := n) (ps := [sn, z C "N", z C "K"])
    (fun r ↦ σ x (ox + r)) (fun r ↦ σ y (oy + r)) hr
    (by simp only [List.map_cons, List.map_nil, hn, z, Size.eval, oe_N, oe_K])
    (hi k) hx (hj k) hy (hi k) hx (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem stepAuto (hn : ∀ k, sn.eval k env = n) (he : ∀ k, sp.eval k env = p)
    (hi : ∀ k, ix.eval k env = ox * C.D.N) (hx : ox + n ≤ x.len C.D C.κ)
    (hd : n ≤ dst.len C.D C.κ) :
    Step C F₀ env (auto C sn sp (refK x ix) dst) σ
      (write σ dst 0 n fun r ↦ (setting C.D).E.σ ((setting C.D).idx p) (σ x (ox + r))) := by
  apply Step.of_out
  intro A k a s F hr _
  simp only [sigma_idx]
  exact ko_Aut (b0 := x) (bo := dst) (n := n) (W := 2 ^ C.D.b) (j := p) (neg := 0)
    (io := origin) (oo := 0) (ps := [sn, z C "N", z C "K", z C "W", sp, .const 0])
    (fun r ↦ σ x (ox + r)) hr
    (by simp only [List.map_cons, List.map_nil, hn, he, z, Size.eval, oe_N, oe_K, oe_W])
    (hi k) hx (by simIx) (by rw [zero_add]; exact hd) (fun _ _ ↦ rfl)

/-- The transposed gadget inverse stored in one buffer. -/
def GAt (D : Dims) (f : ℕ → Rg D) (M : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) : Prop :=
  ∀ c x : Col D.K, f (colIdx c * C2 D + colIdx x) = (setting D).ginv M x c

theorem gAt_write {f g : ℕ → Rg D} {M : Matrix (Fin 2) (Col (setting D).τ) (Rg D)}
    (h : MatAtK D f 0 M) : GAt D (upd g 0 (G4 D) (ginvF D f)) M := by
  intro c x
  have hq := mul_add_lt_mul (colIdx_lt c) (colIdx_lt x)
  rw [show C2 D * C2 D = G4 D by simp only [C2, G4]; ring] at hq
  rw [upd_all _ _ _ hq, ginvF_at h]

theorem matProd_at {f g u : ℕ → Rg D} {b d : ℕ}
    {M N : Matrix (Fin 2) (Col (setting D).τ) (Rg D)} (h : MatAtK D f b M) (hg : GAt D g N) :
    MatAtK D (upd u d (2 * C2 D) (mmF D (C2 D) (C2 D) (fun r ↦ f (b + r)) g)) d
      (M * (setting D).ginv N) := by
  intro a c
  refine (upd_in _ _ (mul_add_lt_mul a.isLt (colIdx_lt c))).trans ?_
  exact mm_row (M := M) (G := (setting D).ginv N) (r := a)
    (f := fun r ↦ f (b + r)) (u := a) (h a) hg c

theorem simProd_at {f g u : ℕ → Rg D} {b d : ℕ} {M : SimMat (Wb D) (Jh D) (setting D)}
    {N : Matrix (Fin 2) (Col (setting D).τ) (Rg D)} (h : SimAt D f b M) (hg : GAt D g N) :
    SimAt D (upd u d (nR D) (mmF D (C2 D) (C2 D) (fun r ↦ f (b + r)) g)) d
      (M * (setting D).ginv N) := by
  intro l c
  refine (upd_in _ _ (mul_add_lt_mul (lIdx_lt l) (colIdx_lt c))).trans ?_
  exact mm_row (M := M) (G := (setting D).ginv N) (r := l)
    (f := fun r ↦ f (b + r)) (u := lIdx D l) (h l) hg c

end AdvancedCryptography.ExpLUT.Red.Key.Sim

end
