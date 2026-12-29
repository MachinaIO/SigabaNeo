import PE.ExpLUT.ReductionKeySimOps
import PE.ExpLUT.RunKeyGenA6

/-!
# Reset and scale operations for the simulated lookup

The mask clears the full simulation matrix. Two applications of `ScaleG` form the rows of
the scaled gadget used by both products in each iteration.
-/

set_option maxRecDepth 100000
set_option linter.overlappingInstances false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Sim

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

variable {D : Dims} {C : Consts} {F₀ : String → List ℕ} {env : String → ℕ} {σ : Mem C.D}

private theorem mask_zero_output (D : Dims) (n : ℕ) (x : List ℕ) (cs : List Bool) :
    Mask.meaning [n * D.N, D.K] [[0], x] cs = [rlist D.N D.K n (fun _ ↦ (0 : Rg D))] := by
  rw [mask_meaning_zero, zeros]
  exact congrArg (fun l ↦ [l]) (rlist_zero D.N D.K n).symm

private theorem mem_zbit (C : Consts) : "r.zbit" ∈ ownNames C := by
  rw [ownNames_eq]
  decide +kernel

private theorem mask_inputs {F : String → List ℕ} {k : ℕ} {ps : List Size}
    (hp : ps.map (·.eval k env) = [nR C.D * C.D.N, C.D.K])
    (hz : F "r.zbit" = [0]) (hr : KRep C F σ) :
    rdIns k env F ⟨Mask, Mask.tm⟩ ps [⟨"r.zbit", origin⟩, refK .R] =
      [[0], rlist C.D.N C.D.K (nR C.D) (σ .R)] := by
  have hl : (F KB.R.name).length = nR C.D * C.D.N := kb_len_F hr .R
  simp only [rdIns, hp, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
    refK, Mask, pt, origin, Index.eval, Size.eval, List.sum_nil, add_zero, List.drop_zero, hz]
  change [[0], (F KB.R.name).take (nR C.D * C.D.N)] = _
  rw [List.take_of_length_le hl.le, hr .R]
  rfl

/-- The guard is the constant zero bit in the complement of the ring buffers. -/
theorem stepMaskZero (hz : F₀ "r.zbit" = [0]) :
    Step C F₀ env (.call ⟨Mask, Mask.tm⟩ [.mul (z C "nR") (z C "N"), z C "K"]
      [⟨"r.zbit", origin⟩, refK .R] [refK .R]) σ
      (write σ .R 0 (nR C.D) (fun _ ↦ 0)) := by
  apply Step.of_out
  intro A k a s F hr hu
  have hbit : F "r.zbit" = [0] :=
    (hu _ (by intro b; cases b <;> decide)).trans hz
  let ps : List Size := [.mul (z C "nR") (z C "N"), z C "K"]
  have hp : ps.map (·.eval k env) = [nR C.D * C.D.N, C.D.K] := by
    simp only [ps, List.map_cons, List.map_nil, Size.eval, z, oe_nR, oe_N, oe_K]
  have hrd := mask_inputs hp hbit hr
  refine k_call (bo := .R) (oo := 0) (io := origin) (n := nR C.D) (ps := ps)
    (op := ⟨Mask, Mask.tm⟩) (ins := [⟨"r.zbit", origin⟩, refK .R]) hr rfl rfl ?_ ?_ rfl rfl
    (fun cs ↦ by rw [hrd, hp]; exact mask_zero_output C.D _ _ cs)
    (by simIx) (by rw [zero_add]; exact le_rfl)
  · rw [hp]
    simp only [Mask, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro q (rfl | rfl)
    · refine ⟨mem_zbit C, ?_⟩
      change 0 + 1 ≤ (F "r.zbit").length
      rw [hbit]
      exact le_rfl
    · refine ⟨mem_kb C .R, ?_⟩
      change 0 + nR C.D * C.D.N ≤ (F KB.R.name).length
      rw [zero_add, kb_len_F hr]
      exact le_rfl
  · rw [hrd, hp]
    simp only [Mask, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro q (rfl | rfl) y hy
    · obtain rfl := List.mem_singleton.mp hy
      exact Nat.two_pow_pos _
    · exact rlist_D_lt C.D _ y hy

theorem stepScale {j : ℕ} {b : KB} {dst : Index} {o : ℕ}
    (hj : env "j" = j) (hbound : j < 2 ^ C.D.b)
    (α : Rg C.D) (hα : σ .coef j = α) (e : ℕ → Rg C.D)
    (hb : 2 ≤ b.len C.D C.κ) (he : ∀ r < 2, σ b r = e r)
    (ho : ∀ k, dst.eval k env = o * C.D.N) (hl : o + C2 C.D ≤ M4 C.D) :
    Step C F₀ env (scale C b dst) σ (write σ .aG o (C2 C.D) (KGA.sgF α e)) := by
  apply Step.of_out
  intro A k a s F hr _
  have h := ko_ScaleG (A := A) (kA := k) (a := a) (s := s) (env := env)
    (b0 := .coef) (b1 := b) (bo := .aG) (mm := 1)
    (i0 := addr C (.var "j")) (i1 := origin) (io := dst) (o0 := j) (o1 := 0) (oo := o)
    (ps := [.const 1, z C "N", z C "K"]) (fun _ ↦ α) e hr
    (by simp only [List.map_cons, List.map_nil, Size.eval, z, oe_N, oe_K])
    (by simp only [Index.eval, addr, Size.eval, z, oe_N, hj, List.map_nil, List.sum_nil, add_zero])
    hbound (by simIx) (by rw [zero_add]; exact hb) (ho k) (by rw [one_mul]; exact hl)
    (by
      intro r hr
      obtain rfl : r = 0 := by omega
      exact hα)
    (fun r hr ↦ by rw [zero_add]; exact he r hr)
  rw [one_mul] at h
  exact h

theorem matrix_offset_lt (a : Fin 2) (c : Col D.K) :
    (a : ℕ) * C2 D + cIdx c < M4 D := by
  have h := lt_blk a.isLt (cIdx_lt c)
  exact h.trans_eq (by simp only [C2, M4]; ring)

theorem scale_rows (g : ℕ → Rg D) (α : Rg D) :
    MatAtK D (upd (upd g 0 (C2 D) (KGA.sgF α KGA.e10F)) (C2 D) (C2 D)
      (KGA.sgF α KGA.e01F)) 0 (α • (setting D).G) := by
  intro a c
  rw [zero_add]
  have hq := matrix_offset_lt (D := D) a c
  exact (KGA.smulG_entry' g α hq).trans (KGA.matF_idx _ a c)

theorem lut_mat_add {f g : ℕ → Rg D}
    {B X : Matrix (Fin 2) (Col (setting D).τ) (Rg D)}
    (hf : MatAtK D f 0 B) (hg : MatAtK D g 0 X) :
    MatAtK D (upd f 0 (M4 D) (fun r ↦ f (0 + r) + g (0 + r))) 0 (B + X) := by
  intro a c
  exact (upd_mid (matrix_offset_lt (D := D) a c)).trans (congrArg₂ (· + ·) (hf a c) (hg a c))

theorem lut_sim_add {f g : ℕ → Rg D} {B X : SimMat (Wb D) (Jh D) (setting D)}
    (hf : SimAt D f 0 B) (hg : SimAt D g 0 X) :
    SimAt D (upd f 0 (nR D) (fun r ↦ f (0 + r) + g (0 + r))) 0 (B + X) := by
  intro l c
  have hq : lIdx D l * C2 D + cIdx c < nR D := lt_blk (lIdx_lt l) (cIdx_lt c)
  exact (upd_mid hq).trans (congrArg₂ (· + ·) (hf l c) (hg l c))

end AdvancedCryptography.ExpLUT.Red.Key.Sim

end
