import PE.ExpLUT.ReductionKeySimAdd
import PE.ExpLUT.ReductionKeySimGC
import PE.ExpLUT.ReductionKeySimPerm

/-!
# The simulated automorphism

The permutation and helper product initialize a block of the next round. The digit,
inverse-helper and forward-helper updates complete that block. The prefix containing
the input blocks and earlier outputs is preserved throughout.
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


set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

variable {D : Dims} {κ : ℕ} {C : Consts} {F₀ : String → List ℕ} {env : String → ℕ}
  {σ : Mem C.D} {m : MPKt C.D C.κ} {ct : CTt C.D C.κ} {zr : Bits C.D C.κ}
  {t j : ℕ} {A : Mat C.D} {R : RMat C.D} {μ : Rg C.D}

def autoPair (C : Consts) : List Node :=
  [auto C (.const 1) (.var "j") (refK .mu2) .mj,
   auto C (.const 1) expT (refK .mj) .mj]

theorem seqAutoPair (ht : env "t" = t) (hj : env "j" = j) (hμ : σ .mu2 0 = μ) :
    Seq C F₀ env (autoPair C) σ (fun τ ↦ Frame σ τ [.mj] ∧ τ .mj 0 =
      (setting C.D).E.σ ((setting C.D).idx (2 ^ t)) ((setting C.D).E.σ ((setting C.D).idx j) μ)) := by
  unfold autoPair
  refine Seq.step (stepAuto (x := .mu2) (dst := .mj) (n := 1) (p := j) (ox := 0)
    (fun _ ↦ rfl) (fun _ ↦ hj) (by intro; simIx) le_rfl le_rfl) ?_
  refine Seq.step (stepAuto (x := .mj) (dst := .mj) (n := 1) (p := 2 ^ t) (ox := 0)
    (fun _ ↦ rfl) (by intro; simp only [Size.eval, expT, ht]) (by intro; simIx) le_rfl le_rfl)
    (Seq.nil ?_)
  refine ⟨(Frame.refl.put (by decide)).put (by decide), ?_⟩
  simp only [write_eq, upd_all _ _ _ (show 0 < 1 by decide), zero_add, hμ]

theorem aut_formula (e : ℕ) (H : Mat D) (Ad : DMat D) (A : Mat D) (h : Column D → Rg D)
    (μ : Rg D) (Rhf RC : RMat D) (i : RowId D) (Z : ZMat D) (R : RMat D) :
    simPerm e R * (setting D).ginv (gcAut (setting D) ((setting D).idx e) H h) +
        jβ i (columnSum (autMat (setting D) ((setting D).idx e) A) Z) +
        (setting D).E.σ ((setting D).idx e) μ • RC +
        Rhf * (setting D).ginv (autMid (setting D) ((setting D).idx e) Ad A) =
      simAut e H Ad A h μ Rhf RC (fun d ↦ jβ i (Z d)) R := by
  rw [simAut, simMul, simS_beta, add_comm (_ + _) (_ * _), add_comm (simPerm _ _ * _)]

/-- The new simulation matrix of round `t` from the corresponding input matrices. -/
def autR (m : MPKt D κ) (ct : CTt D κ) (zr : Bits D κ) (t : Fin D.b) (j : ℕ)
    (μ : Rg D) (A : Mat D) (R : RMat D) : RMat D :=
  simAut (2 ^ (t : ℕ)) (m.H (t, 1)) (m.Aaut t) A (ct.h (t, 1))
    ((setting D).E.σ ((setting D).idx j) μ)
    (jη (setting D).row0 (t, 0)) (jη ((setting D).rowT t) (t, 1))
    (fun d ↦ jβ ((setting D).rowT t) ((program zr).Raut t d)) R

def autWrites : List KB := [.Rp, .Gc, .g2, .VC, .Rr, .sv, .mj]

set_option maxHeartbeats 1600000 in
theorem seqAut (ht : env "t" = t) (hj : env "j" = j) (htb : t < C.D.b) (hj' : j < 2 ^ t)
    (hm : ListAt C.D (σ .mpk) (mpkList m)) (hc : ListAt C.D (σ .ct) (ctList ct))
    (hz : ZmAt C.D C.κ (σ .Zm) zr) (hμ : σ .mu2 0 = μ)
    (hVA : GAt C.D (σ .VA) (autMat (setting C.D) ((setting C.D).idx (2 ^ t)) A))
    (hVM : GAt C.D (σ .VM) (autMid (setting C.D) ((setting C.D).idx (2 ^ t)) (m.Aaut ⟨t, htb⟩) A))
    (hR : SimAt C.D (σ .Rr) (j * nR C.D) R) :
    Seq C F₀ env (autSeg C) σ (fun τ ↦ Frame σ τ autWrites ∧
      (∀ q < (2 ^ t + j) * nR C.D, τ .Rr q = σ .Rr q) ∧
      SimAt C.D (τ .Rr) ((2 ^ t + j) * nR C.D) (autR m ct zr ⟨t, htb⟩ j μ A R)) := by
  have hnext : 2 ^ t + j < 2 ^ C.D.b := by
    have h := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) htb
    rw [pow_succ] at h
    omega
  have ho : oAu C.D C.κ + t * CD C.D + CD C.D ≤ nP C.D C.κ := by
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (mul_add_le_mul htb) _
  have hq : ∀ k c w, (betaBase C).eval k (bindVar (bindVar env "c" c) "w" w) =
      ((2 ^ t + j) * nR C.D + (setting C.D).rowT t * C.D.mb * C2 C.D) * C.D.N := by
    intro k c w
    simp only [betaBase, simBase, nextBlock, expT, z, Size.eval, oe_nR, oe_mb, oe_C2, oe_N,
      rowT_val (S := setting C.D) htb, bv_keep _ _ (by decide : "t" ≠ "w"),
      bv_keep _ _ (by decide : "j" ≠ "w"), bv_keep _ _ (by decide : "t" ≠ "c"),
      bv_keep _ _ (by decide : "j" ≠ "c"), ht, hj]
  rw [autSeg, List.append_assoc]
  refine Seq.append (seqPerm ht hj htb hj' hR) ?_
  rintro ρ ⟨hf, hp⟩
  refine Seq.append (seqGC (m := m) (ct := ct) ht hj htb hj' ?_ ?_ hp) ?_
  · rw [hf .mpk (by decide)]; exact hm
  · rw [hf .ct (by decide)]; exact hc
  rintro ξ ⟨hg, hprefix, hgR⟩
  have hf₁ : Frame σ ξ autWrites := (hf.weaken (by decide)).trans (hg.weaken (by decide))
  change Seq C F₀ env (addDigits C "oAu" "t" (betaBase C) ::
    (autoPair C ++ [addInv C, addFwd C])) ξ _
  refine Seq.cons (runAddDigits (src := "oAu") (v := "t") (i := (setting C.D).rowT t)
    (Z := (program zr).Raut ⟨t, htb⟩)
    (A := autMat (setting C.D) ((setting C.D).idx (2 ^ t)) A)
    (by decide) (by rw [oe_oAu, ht]) ho (mul_add_le_mul hnext) hq ?_ ?_) ?_
  · rw [hf₁ .Zm (by decide)]
    exact read_Raut hz ⟨t, htb⟩
  · rw [hf₁ .VA (by decide)]
    exact hVA
  intro υ hu
  have hf₂ : Frame σ υ autWrites := hf₁.trans (hu.1.weaken (by decide))
  refine Seq.append (seqAutoPair (μ := μ) ht hj ?_) ?_
  · rw [hf₂ .mu2 (by decide)]
    exact hμ
  rintro ν ⟨hv, hvμ⟩
  have hf₃ : Frame σ ν autWrites := hf₂.trans (hv.weaken (by decide))
  have hVM' := hVM
  rw [← hf₃ .VM (by decide)] at hVM'
  have hR' := hu.matrix hgR
  rw [← hv .Rr (by decide)] at hR'
  refine Run.mono (seqEta ht hj htb hj' hvμ hVM' hR') ?_
  rintro τ ⟨hτ, he, htotal⟩
  refine ⟨hf₃.trans (hτ.weaken (by decide)), ?_, ?_⟩
  · intro q hlt
    rw [he q hlt, hv .Rr (by decide), hu.earlier q hlt, hprefix q hlt, hf .Rr (by decide)]
  · rw [aut_formula] at htotal
    exact htotal

end AdvancedCryptography.ExpLUT.Red.Key.Sim

end
