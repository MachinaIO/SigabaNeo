import PE.ExpLUT.ReductionKeyLutOps

/-!
# The lookup in one iteration of the simulated evaluation

The two sums use the same gadget inverse. Only the two accumulators and the four
temporary buffers may change, so each iteration reads the original round results.
-/

set_option maxRecDepth 100000
set_option linter.overlappingInstances false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Sim

open SigabaNeo.Encode

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

variable {D : Dims} {C : Consts} {F₀ : String → List ℕ} {env : String → ℕ} {σ : Mem C.D}
  {j : ℕ} {α : Rg C.D}
  {A X : Matrix (Fin 2) (Col (setting C.D).τ) (Rg C.D)}
  {R Y : SimMat (Wb C.D) (Jh C.D) (setting C.D)}

private def lutWrites : List KB := [.aG, .VG, .tA, .Acur, .tR, .R]

private theorem double_C2 (D : Dims) : 2 * C2 D = M4 D := by
  simp only [C2, M4]
  ring

private theorem lutGadget (hj : env "j" = j) (hb : j < 2 ^ C.D.b)
    (hα : σ .coef j = α) (h10 : σ .e10 0 = 1 ∧ σ .e10 1 = 0)
    (h01 : σ .e01 0 = 0 ∧ σ .e01 1 = 1) :
    Seq C F₀ env [scale C .e10 origin, scale C .e01 (addr C (z C "C2")), gi C .aG .VG]
      σ (fun τ ↦ Frame σ τ [.aG, .VG] ∧ GAt C.D (τ .VG) (α • (setting C.D).G)) := by
  have he10 : ∀ r < 2, σ .e10 r = KGA.e10F r := by
    intro r hr
    interval_cases r
    · exact h10.1
    · exact h10.2
  have he01 : ∀ r < 2, σ .e01 r = KGA.e01F r := by
    intro r hr
    interval_cases r
    · exact h01.1
    · exact h01.2
  refine Seq.step (stepScale (b := .e10) (o := 0) hj hb α hα _ le_rfl he10
    (by intro; simIx) (by rw [zero_add, ← double_C2]; omega)) ?_
  refine Seq.step (stepScale (b := .e01) (o := C2 C.D) hj hb α
    (by rw [write_ne (by decide)]; exact hα) KGA.e01F le_rfl
    (by rw [write_ne (by decide)]; exact he01) (by intro; simIx)
    (by rw [← two_mul, double_C2])) ?_
  refine Seq.step (stepGI (x := .aG) (dst := .VG) le_rfl le_rfl) (Seq.nil ?_)
  refine ⟨((Frame.refl.put (by decide)).put (by decide)).put (by decide), ?_⟩
  rw [write_eq]
  apply gAt_write
  rw [write_eq, write_eq]
  exact scale_rows _ _

private def lutASeg (C : Consts) : List Node :=
  [matProd C (.const 2) (refK .Ar (block C "j" "M4")) (refK .VG) (refK .tA),
   accum C (z C "M4") (refK .Acur) (refK .tA)]

private theorem lutA (hj : env "j" = j) (hb : j < 2 ^ C.D.b)
    (hx : MatAtK C.D (σ .Ar) (j * M4 C.D) X) (ha : MatAtK C.D (σ .Acur) 0 A)
    (hg : GAt C.D (σ .VG) (α • (setting C.D).G)) :
    Seq C F₀ env (lutASeg C) σ (fun τ ↦ Frame σ τ [.tA, .Acur] ∧
        MatAtK C.D (τ .Acur) 0 (A + smulPK (setting C.D) α X)) := by
  unfold lutASeg
  refine Seq.step (stepMatProd (x := .Ar) (y := .VG) (dst := .tA) (m := 2)
    (ox := j * M4 C.D) (oo := 0) (by intro; rfl)
    (by intro; simp only [block, addr, Index.eval, Size.eval, z, oe_N, oe_M4, hj,
      List.map_nil, List.sum_nil, add_zero])
    (by rw [double_C2]; exact mul_add_le_mul hb) le_rfl (by intro; simIx)
    (by rw [zero_add, double_C2]; exact le_rfl)) ?_
  refine Seq.step (stepAccum (x := .Acur) (y := .tA) (n := M4 C.D) (ox := 0) (oy := 0)
    (by intro; simIx) (by intro; simIx) (by rw [zero_add]; exact le_rfl)
    (by intro; simIx) (by rw [zero_add]; exact le_rfl)) (Seq.nil ?_)
  refine ⟨(Frame.refl.put (by decide)).put (by decide), ?_⟩
  rw [write_eq, write_ne (by decide), write_eq]
  exact lut_mat_add ha (matProd_at hx hg)

private theorem lutR (hj : env "j" = j) (hb : j < 2 ^ C.D.b)
    (hy : SimAt C.D (σ .Rr) (j * nR C.D) Y) (hr : SimAt C.D (σ .R) 0 R)
    (hg : GAt C.D (σ .VG) (α • (setting C.D).G)) :
    Seq C F₀ env (lutRSeg C) σ (fun τ ↦ Frame σ τ [.tR, .R] ∧
        SimAt C.D (τ .R) 0 (R + Y * (setting C.D).ginv (α • (setting C.D).G))) := by
  unfold lutRSeg
  refine Seq.step (stepMatProd (x := .Rr) (y := .VG) (dst := .tR) (m := nL C.D)
    (ox := j * nR C.D) (oo := 0) (by intro; simIx)
    (by intro; simp only [block, addr, Index.eval, Size.eval, z, oe_N, oe_nR, hj,
      List.map_nil, List.sum_nil, add_zero])
    (mul_add_le_mul hb) le_rfl (by intro; simIx) (by rw [zero_add]; exact le_rfl)) ?_
  refine Seq.step (stepAccum (x := .R) (y := .tR) (n := nR C.D) (ox := 0) (oy := 0)
    (by intro; simIx) (by intro; simIx) (by rw [zero_add]; exact le_rfl)
    (by intro; simIx) (by rw [zero_add]; exact le_rfl)) (Seq.nil ?_)
  refine ⟨(Frame.refl.put (by decide)).put (by decide), ?_⟩
  rw [write_eq, write_ne (by decide), write_eq]
  exact lut_sim_add hr (simProd_at hy hg)

private theorem lutPKStep (hj : env "j" = j) (hb : j < 2 ^ C.D.b)
    (hα : σ .coef j = α) (h10 : σ .e10 0 = 1 ∧ σ .e10 1 = 0)
    (h01 : σ .e01 0 = 0 ∧ σ .e01 1 = 1)
    (hx : MatAtK C.D (σ .Ar) (j * M4 C.D) X) (ha : MatAtK C.D (σ .Acur) 0 A) :
    Seq C F₀ env (lutPKSeg C) σ (fun τ ↦ Frame σ τ [.aG, .VG, .tA, .Acur] ∧
        MatAtK C.D (τ .Acur) 0 (A + smulPK (setting C.D) α X) ∧
        GAt C.D (τ .VG) (α • (setting C.D).G)) := by
  refine Seq.append (ns := lutASeg C) (lutGadget hj hb hα h10 h01) ?_
  rintro τ ⟨hf, hg⟩
  refine Run.mono (lutA hj hb (X := X) (A := A) ?_ ?_ hg) ?_
  · rw [hf .Ar (by decide)]
    exact hx
  · rw [hf .Acur (by decide)]
    exact ha
  · rintro ρ ⟨hf', ha'⟩
    refine ⟨(hf.weaken (by decide)).trans (hf'.weaken (by decide)), ha', ?_⟩
    rw [hf' .VG (by decide)]
    exact hg

private theorem lutStep (hj : env "j" = j) (hb : j < 2 ^ C.D.b)
    (hα : σ .coef j = α) (h10 : σ .e10 0 = 1 ∧ σ .e10 1 = 0)
    (h01 : σ .e01 0 = 0 ∧ σ .e01 1 = 1)
    (hx : MatAtK C.D (σ .Ar) (j * M4 C.D) X) (ha : MatAtK C.D (σ .Acur) 0 A)
    (hy : SimAt C.D (σ .Rr) (j * nR C.D) Y) (hr : SimAt C.D (σ .R) 0 R) :
    Seq C F₀ env [.seq (lutPKSeg C), .seq (lutRSeg C)] σ
      (fun τ ↦ Frame σ τ lutWrites ∧
        MatAtK C.D (τ .Acur) 0 (A + smulPK (setting C.D) α X) ∧
        SimAt C.D (τ .R) 0 (R + Y * (setting C.D).ginv (α • (setting C.D).G))) := by
  refine Seq.cons (lutPKStep hj hb hα h10 h01 hx ha) ?_
  rintro τ ⟨hf, ha', hg⟩
  refine Seq.cons (lutR hj hb (Y := Y) (R := R) ?_ ?_ hg) ?_
  · rw [hf .Rr (by decide)]
    exact hy
  · rw [hf .R (by decide)]
    exact hr
  · rintro ρ ⟨hf', hr'⟩
    refine Seq.nil ⟨(hf.weaken (by decide)).trans (hf'.weaken (by decide)), ?_, hr'⟩
    rw [hf' .Acur (by decide)]
    exact ha'

private theorem lutReset (hz : F₀ "r.zbit" = [0])
    (hzr : ZeroAt C.D (σ .zero) (KB.zero.len C.D C.κ)) :
    Seq C F₀ env [.copy (refK .Acur) (refK .zero) (.mul (z C "M4") (z C "N")),
      .call ⟨Mask, Mask.tm⟩ [.mul (z C "nR") (z C "N"), z C "K"]
        [⟨"r.zbit", origin⟩, refK .R] [refK .R]] σ
      (fun τ ↦ Frame σ τ lutWrites ∧ MatAtK C.D (τ .Acur) 0 0 ∧ SimAt C.D (τ .R) 0 0) := by
  have hl : M4 C.D ≤ KB.zero.len C.D C.κ := Nat.le_add_right _ _
  refine Seq.step (stepCopy (x := .zero) (dst := .Acur) (n := M4 C.D) (ox := 0) (oo := 0)
    (by intro; simIx) (by intro; simIx) (by rw [zero_add]; exact hl)
    (by intro; simIx) (by rw [zero_add]; exact le_rfl)) ?_
  refine Seq.step (stepMaskZero hz) (Seq.nil ?_)
  refine ⟨(Frame.refl.put (by decide)).put (by decide), ?_, ?_⟩
  · rw [write_ne (by decide), write_eq]
    intro a c
    have h := matEntry_lt (D := C.D) a c
    exact (upd_in _ _ h).trans (hzr _ (by rw [zero_add]; exact h.trans_le hl))
  · rw [write_eq]
    intro l c
    exact upd_in _ _ (mul_add_lt_mul (lIdx_lt l) (colIdx_lt c))

/-- The two products accumulate over the same range and use the same coefficient tape. -/
theorem seqLut : LutRun := by
  intro C F₀ env σ P coef A h Q μ Rc hz h10 h01 hzr hc hx hy
  let I (k : ℕ) (τ : Mem C.D) : Prop := Frame σ τ lutWrites ∧
    MatAtK C.D (τ .Acur) 0
      (∑ j ∈ Finset.range k, smulPK (setting C.D) (coef j) (roundsPK P A C.D.b j)) ∧
    SimAt C.D (τ .R) 0
      (∑ j ∈ Finset.range k, simRounds P A h Q μ Rc C.D.b j *
        (setting C.D).ginv (coef j • (setting C.D).G))
  refine Seq.append (ns := [.loop "j" (z C "W") (.seq [.seq (lutPKSeg C), .seq (lutRSeg C)])])
    (lutReset hz hzr) ?_
  intro τ hτ
  have h0 : I 0 τ := by simpa only [I, Finset.range_zero, Finset.sum_empty] using hτ
  refine Seq.cons (Run.loop (m := 2 ^ C.D.b) I (by intro; simIx) h0 ?_) ?_
  · rintro j hj ρ ⟨hf, ha, hr⟩
    simp only [I, Finset.sum_range_succ]
    refine Run.mono (lutStep (j := j) (α := coef j) (X := roundsPK P A C.D.b j)
      (Y := simRounds P A h Q μ Rc C.D.b j) (by simp [bindVar]) hj ?_ ?_ ?_ ?_ ha ?_ hr) ?_
    · rw [hf .coef (by decide)]
      exact hc j hj
    · rw [hf .e10 (by decide)]
      exact h10
    · rw [hf .e01 (by decide)]
      exact h01
    · rw [hf .Ar (by decide)]
      exact hx j hj
    · rw [hf .Rr (by decide)]
      exact hy j hj
    · rintro _ ⟨hf', ha', hr'⟩
      exact ⟨hf.trans hf', ha', hr'⟩
  · rintro _ ⟨hf, ha, hr⟩
    exact Seq.nil ⟨hf.weaken (by decide +kernel), ha, hr⟩

end AdvancedCryptography.ExpLUT.Red.Key.Sim

end
