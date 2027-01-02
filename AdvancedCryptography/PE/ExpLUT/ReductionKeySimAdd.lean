import PE.ExpLUT.ReductionKeySimBeta

/-!
# Adding the two helper blocks in a simulated automorphism

The inverse helper contributes a scaled diagonal. The forward helper contributes the
gadget inverse of the intermediate matrix, read from the transposed buffer. Both loops
write only to the new simulation block.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Sim

open SigabaNeo.Encode

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

variable {D : Dims} {C : Consts} {F₀ : String → List ℕ} {env : String → ℕ}
  {σ : Mem C.D} {t j : ℕ}

private def etaPos (o : ℕ) (i : RowId D) (k : Jh D) (p : Column D × Column D) : ℕ :=
  pos o (.inr (i, k, p.1)) p.2

private def diagPos (o : ℕ) (i : RowId D) (k : Jh D) (c : Column D) : ℕ :=
  pos o (.inr (i, k, c)) c

private theorem etaPos_inj (o : ℕ) (i : RowId D) (k : Jh D) :
    Function.Injective (etaPos o i k) := by
  rintro ⟨x, c⟩ ⟨y, d⟩ h
  obtain ⟨hl, hc⟩ := pos_eq.mp h
  simp only [Sum.inr.injEq, Prod.mk.injEq] at hl
  exact Prod.ext hl.2.2 hc

private theorem diagPos_inj (o : ℕ) (i : RowId D) (k : Jh D) :
    Function.Injective (diagPos o i k) :=
  fun _ _ h ↦ (pos_eq.mp h).2

private theorem eta_hit (i : RowId D) (k : Jh D) (c : Column D) :
    jη (S := setting D) (Wb := Wb D) i k (.inr (i, k, c)) c = 1 := by
  rw [jη_eq, ite_eq_left rfl]

private theorem eta_miss {i : RowId D} {k : Jh D} {l : Row D} {c : Column D}
    (hne : l ≠ .inr (i, k, c)) : jη (S := setting D) i k l c = 0 := by
  rw [jη_eq, ite_eq_right (fun h ↦ hne (lIdx_injective h))]

private theorem diag_matrix {σ τ : Mem D} {o : ℕ} {i : RowId D} {k : Jh D}
    {R : RMat D} {μ : Rg D}
    (h : Batch [.Rr] .Rr (diagPos o i k) (fun _ v ↦ v + μ) (fun _ ↦ True) σ τ)
    (hR : SimAt D (σ .Rr) o R) :
    SimAt D (τ .Rr) o (R + μ • jη i k) := by
  intro l c
  change τ .Rr (pos o l c) = R l c + μ * jη (S := setting D) i k l c
  by_cases he : l = .inr (i, k, c)
  · subst l
    rw [eta_hit, mul_one]
    exact (h.2.1 c trivial).trans (congrArg (· + μ) (hR (.inr (i, k, c)) c))
  · rw [eta_miss he, mul_zero, add_zero]
    refine (h.2.2 _ ?_).trans (hR l c)
    intro x _ hx
    obtain ⟨hl, rfl⟩ := pos_eq.mp hx
    exact he hl.symm

private theorem eta_matrix {σ τ : Mem D} {o : ℕ} {i : RowId D} {k : Jh D}
    {R : RMat D} {M : Mat D}
    (h : Batch [.Rr] .Rr (etaPos o i k) (fun p v ↦ v + (setting D).ginv M p.1 p.2)
      (fun _ ↦ True) σ τ)
    (hR : SimAt D (σ .Rr) o R) :
    SimAt D (τ .Rr) o (R + jη i k * (setting D).ginv M) := by
  intro l c
  change τ .Rr (pos o l c) = R l c + (jη (S := setting D) i k * (setting D).ginv M) l c
  rw [Matrix.mul_apply]
  by_cases he : ∃ x : Column D, l = .inr (i, k, x)
  · obtain ⟨x, rfl⟩ := he
    rw [Fintype.sum_eq_single x ?_, eta_hit, one_mul]
    · exact (h.2.1 (x, c) trivial).trans
        (congrArg (· + (setting D).ginv M x c) (hR (.inr (i, k, x)) c))
    · intro y hy
      rw [eta_miss, zero_mul]
      intro hxy
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hxy
      exact hy hxy.2.2.symm
  · rw [Finset.sum_eq_zero ?_, add_zero]
    · refine (h.2.2 _ ?_).trans (hR l c)
      intro p _ hp
      exact he ⟨p.1, (pos_eq.mp hp).1.symm⟩
    · intro x _
      rw [eta_miss (fun h ↦ he ⟨x, h⟩), zero_mul]

private theorem runAddInv {μ : Rg C.D} (ht : env "t" = t) (hj : env "j" = j)
    (htb : t < C.D.b) (ho : (2 ^ t + j) * nR C.D + nR C.D ≤ KB.Rr.len C.D C.κ)
    (hμ : σ .mj 0 = μ) :
    Run C F₀ env (addInv C) σ (Batch [.Rr] .Rr
      (diagPos ((2 ^ t + j) * nR C.D) ((setting C.D).rowT t) (⟨t, htb⟩, 1))
      (fun _ v ↦ v + μ) (fun _ ↦ True) σ) := by
  let o := (2 ^ t + j) * nR C.D
  let i := (setting C.D).rowT t
  let k : Jh C.D := (⟨t, htb⟩, 1)
  unfold addInv
  refine Batch.loop (fun p ↦ colIdx p) (diagPos_inj o i k) (m := C2 C.D)
    (fun p ↦ c_lt p) (by intro; simIx) ?_
  intro u hu τ hτ
  obtain ⟨c, rfl⟩ := col_of_lt hu
  have hx := (pos_lt o (.inr (i, k, c)) c).trans_le ho
  refine Step.then_run (stepAccum (x := .Rr) (y := .mj) (n := 1) (ox := diagPos o i k c)
    (oy := 0) (by intro; rfl) ?_ hx (by intro; simIx) le_rfl) ?_
  · intro a
    simp only [Index.eval, Size.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      simBase, nextBlock, etaRow, etaBase, fwd, expT, z, oe_W, oe_mb, oe_nR, oe_C2, oe_N,
      oe_J2, bv_eq, bv_keep _ _ (by decide : "t" ≠ "c"), bv_keep _ _ (by decide : "j" ≠ "c"),
      ht, hj, diagPos, pos, lIdx, jIdx, o, i, k, rowT_val (S := setting C.D) htb, Fin.val_one]
    ring
  · refine Batch.single (j := c) (by decide) ?_ rfl ?_
    · intro p
      exact ⟨fun h ↦ colIdx_injective (D := C.D) h.2, fun he ↦ ⟨trivial, congrArg colIdx he⟩⟩
    · simp only [Nat.add_zero, hτ .mj (by decide), hμ]

private theorem runAddFwd {M : Mat C.D} (ht : env "t" = t) (hj : env "j" = j)
    (htb : t < C.D.b) (ho : (2 ^ t + j) * nR C.D + nR C.D ≤ KB.Rr.len C.D C.κ)
    (hg : GAt C.D (σ .VM) M) :
    Run C F₀ env (addFwd C) σ (Batch [.Rr] .Rr
      (etaPos ((2 ^ t + j) * nR C.D) (setting C.D).row0 (⟨t, htb⟩, 0))
      (fun p v ↦ v + (setting C.D).ginv M p.1 p.2) (fun _ ↦ True) σ) := by
  let o := (2 ^ t + j) * nR C.D
  let i := (setting C.D).row0
  let k : Jh C.D := (⟨t, htb⟩, 0)
  unfold addFwd
  refine Batch.loop (fun p ↦ colIdx p.1) (etaPos_inj o i k) (m := C2 C.D)
    (fun p ↦ c_lt p.1) (by intro; simIx) ?_
  intro u hu τ hτ
  obtain ⟨c, rfl⟩ := col_of_lt hu
  refine Batch.loop (fun p ↦ colIdx p.2) (etaPos_inj o i k) (m := C2 C.D)
    (fun p ↦ c_lt p.2) (by intro; simIx) ?_
  intro v hv ρ hρ
  obtain ⟨d, rfl⟩ := col_of_lt hv
  have hx := (pos_lt o (.inr (i, k, c)) d).trans_le ho
  refine Step.then_run (stepAccum (x := .Rr) (y := .VM) (n := 1)
    (ox := etaPos o i k (c, d)) (oy := pair C.D d c) (by intro; rfl) ?_ hx ?_
    (pair_lt d c)) ?_
  · intro a
    rw [eval_pair, bv_eq, bv_keep _ _ (by decide : "c" ≠ "d"), bv_eq]
    simp only [simBase, nextBlock, etaRow, etaBase, fwd, expT, Size.eval, z, oe_W, oe_mb,
      oe_nR, oe_C2, oe_N, bv_keep _ _ (by decide : "t" ≠ "d"),
      bv_keep _ _ (by decide : "t" ≠ "c"), bv_keep _ _ (by decide : "j" ≠ "d"),
      bv_keep _ _ (by decide : "j" ≠ "c"), ht, hj, etaPos, pos, lIdx, jIdx, o, i, k,
      Setting.row0, Fin.val_zero]
    ring
  · intro a
    rw [eval_pair, bv_eq, bv_keep _ _ (by decide : "c" ≠ "d"), bv_eq]
    simp only [Size.eval, zero_add, pair]
  · refine Batch.single (j := (c, d)) (by decide) ?_ rfl ?_
    · intro p
      constructor
      · rintro ⟨⟨_, hc⟩, hd⟩
        exact Prod.ext (colIdx_injective (D := C.D) hc) (colIdx_injective (D := C.D) hd)
      · rintro rfl
        exact ⟨⟨trivial, rfl⟩, rfl⟩
    · simp only [Nat.add_zero, hρ .VM (by decide), hτ .VM (by decide)]
      exact congrArg _ (hg d c)

/-- Add both helper contributions and preserve the preceding simulation blocks. -/
theorem seqEta {R : RMat C.D} {M : Mat C.D} {t j : ℕ} {μ : Rg C.D}
    (ht : env "t" = t) (hj : env "j" = j) (htb : t < C.D.b) (hj' : j < 2 ^ t)
    (hμ : σ .mj 0 = μ) (hg : GAt C.D (σ .VM) M)
    (hR : SimAt C.D (σ .Rr) ((2 ^ t + j) * nR C.D) R) :
    Seq C F₀ env [addInv C, addFwd C] σ (fun τ ↦ Frame σ τ [.Rr] ∧
      (∀ q < (2 ^ t + j) * nR C.D, τ .Rr q = σ .Rr q) ∧
      SimAt C.D (τ .Rr) ((2 ^ t + j) * nR C.D)
        (R + μ • jη (S := setting C.D) (Wb := Wb C.D) ((setting C.D).rowT t) (⟨t, htb⟩, 1) +
          jη (S := setting C.D) (Wb := Wb C.D) (setting C.D).row0 (⟨t, htb⟩, 0) *
            (setting C.D).ginv M)) := by
  have hnext : 2 ^ t + j < 2 ^ C.D.b := by
    have h := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) htb
    rw [pow_succ] at h
    omega
  have ho : (2 ^ t + j) * nR C.D + nR C.D ≤ KB.Rr.len C.D C.κ := mul_add_le_mul hnext
  refine Seq.cons (runAddInv ht hj htb ho hμ) ?_
  intro τ hτ
  have hg' : GAt C.D (τ .VM) M := by rw [hτ.1 .VM (by decide)]; exact hg
  refine Seq.cons (runAddFwd ht hj htb ho hg') (fun ρ hρ ↦ Seq.nil ?_)
  refine ⟨hτ.1.trans hρ.1, ?_, eta_matrix hρ (diag_matrix hτ hR)⟩
  intro q hq
  refine (hρ.2.2 q ?_).trans (hτ.2.2 q ?_)
  · intro p _
    exact (hq.trans_le (pos_ge _ (.inr ((setting C.D).row0, (⟨t, htb⟩, 0), p.1)) p.2)).ne'
  · intro c _
    exact (hq.trans_le (pos_ge _ (.inr ((setting C.D).rowT t, (⟨t, htb⟩, 1), c)) c)).ne'

end AdvancedCryptography.ExpLUT.Red.Key.Sim

end
