import PE.ExpLUT.ReductionKeySimDigit
import PE.ExpLUT.ReductionKeySimGC

/-!
# Public matrices in the simulated automorphism

The old block is read before writing the next one. Both intermediate decompositions
are retained because the simulation uses the same columns in its subsequent updates.
-/

set_option maxRecDepth 100000
set_option linter.overlappingInstances false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Sim

open SigabaNeo.Encode

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

variable {C : Consts} {F₀ : String → List ℕ} {env : String → ℕ} {σ : Mem C.D}
    {A : Mat C.D} {t j : ℕ} {m : MPKt C.D C.κ}

private theorem seqAk (ht : env "t" = t) (hj : env "j" = j) (hb : j < 2 ^ C.D.b)
    (ha : MatAtK C.D (σ .Ar) (j * M4 C.D) A) :
    Seq C F₀ env [auto C (z C "M4") expT (refK .Ar (block C "j" "M4")) .Ak, gi C .Ak .VA]
      σ (fun τ ↦ Frame σ τ [.Ak, .VA] ∧
        GAt C.D (τ .VA) (autMat (setting C.D) ((setting C.D).idx (2 ^ t)) A)) := by
  refine Seq.step (stepAuto (x := .Ar) (dst := .Ak) (n := M4 C.D)
    (p := 2 ^ t) (ox := j * M4 C.D) (by intro; simIx)
    (by intro; simp only [expT, Size.eval, ht])
    (by intro; simp only [block, addr, Index.eval, Size.eval, z, oe_N, oe_M4, hj,
      List.map_nil, List.sum_nil, add_zero]) (mul_add_le_mul hb) le_rfl) ?_
  refine Seq.step (stepGI (x := .Ak) (dst := .VA) le_rfl le_rfl) (Seq.nil ?_)
  refine ⟨(Frame.refl.put (by decide)).put (by decide), ?_⟩
  rw [write_eq]
  apply gAt_write
  rw [write_eq]
  intro a c
  refine (upd_in _ _ (matEntry_lt (D := C.D) a c)).trans ?_
  exact congrArg ((setting C.D).E.σ ((setting C.D).idx (2 ^ t))) (ha a c)

private theorem seqMid (ht : env "t" = t) (htb : t < C.D.b)
    (hm : ListAt C.D (σ .mpk) (mpkList m))
    (hg : GAt C.D (σ .VA) (autMat (setting C.D) ((setting C.D).idx (2 ^ t)) A)) :
    Seq C F₀ env [mulDigit C "oAaut" "t" .Mid, gi C .Mid .VM] σ
      (fun τ ↦ Frame σ τ [.Mid, .VM] ∧
        GAt C.D (τ .VM) (autMid (setting C.D) ((setting C.D).idx (2 ^ t))
          (m.Aaut ⟨t, htb⟩) A)) := by
  have hl : Arch.oAaut C.D C.κ + t * AD C.D + AD C.D ≤ EncRun.P C.D C.κ := by
    have h := mul_add_le_mul (n := AD C.D) htb
    unfold EncRun.P Arch.od
    omega
  refine Seq.cons (runDigit (dst := .Mid) (src := "oAaut") (v := "t")
    (by intro; simp only [atBase, addr, Index.eval, Size.eval, z, oe_N, oe_AD, oe_oAaut,
      ht, List.map_nil, List.sum_nil, add_zero]) hl le_rfl (read_Aaut hm ⟨t, htb⟩) hg) ?_
  rintro τ ⟨hf, ha⟩
  refine Seq.step (stepGI (x := .Mid) (dst := .VM) le_rfl le_rfl) (Seq.nil ?_)
  refine ⟨(hf.weaken (by decide)).put (by decide), ?_⟩
  rw [write_eq]
  exact gAt_write ha

private def autProd (C : Consts) : Node :=
  matProd C (.const 2) (refK .mpk (helper C "oH" fwd)) (refK .VM)
    (refK .Ar (addr C (nextBlock C "M4")))

/-- The public part of one doubling step, including both intermediate decompositions. -/
theorem seqAutPK (ht : env "t" = t) (hj : env "j" = j) (htb : t < C.D.b)
    (hj' : j < 2 ^ t) (hm : ListAt C.D (σ .mpk) (mpkList m))
    (ha : MatAtK C.D (σ .Ar) (j * M4 C.D) A) :
    Seq C F₀ env (autPKSeg C) σ (fun τ ↦ Frame σ τ [.Ak, .VA, .Mid, .VM, .Ar] ∧
      (∀ q < (2 ^ t + j) * M4 C.D, τ .Ar q = σ .Ar q) ∧
      GAt C.D (τ .VA) (autMat (setting C.D) ((setting C.D).idx (2 ^ t)) A) ∧
      GAt C.D (τ .VM) (autMid (setting C.D) ((setting C.D).idx (2 ^ t)) (m.Aaut ⟨t, htb⟩) A) ∧
      MatAtK C.D (τ .Ar) ((2 ^ t + j) * M4 C.D) (autPK (setting C.D)
        ((setting C.D).idx (2 ^ t)) (m.H (⟨t, htb⟩, 0)) (m.Aaut ⟨t, htb⟩) A)) := by
  let k : Jh C.D := (⟨t, htb⟩, 0)
  have hk : jIdx k = 2 * t := by simp [jIdx, k, Nat.mul_comm]
  have hnext : 2 ^ t + j < 2 ^ C.D.b := by
    have h := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) htb
    rw [pow_succ] at h
    omega
  refine Seq.append (ns := [mulDigit C "oAaut" "t" .Mid, gi C .Mid .VM, autProd C])
    (seqAk ht hj (by omega) ha) ?_
  rintro τ ⟨hf, hva⟩
  refine Seq.append (ns := [autProd C]) (seqMid ht htb (m := m) ?_ hva) ?_
  · rw [hf .mpk (by decide)]
    exact hm
  rintro ρ ⟨hf', hvm⟩
  unfold autProd
  refine Seq.step (stepMatProd (x := .mpk) (y := .VM) (dst := .Ar) (m := 2)
    (ox := Arch.oH C.D + jIdx k * M4 C.D) (oo := (2 ^ t + j) * M4 C.D)
    (by intro; rfl)
    (by intro; simp [Index.eval, helper, addr, Size.eval, z, fwd, ht, hk, oe_oH, oe_N, oe_M4])
    (by rw [twoC2]; exact public_H_le k) le_rfl
    (by intro; simp only [Index.eval, Size.eval, addr, nextBlock, expT, z, ht, hj, oe_N,
      oe_M4, List.map_nil, List.sum_nil, add_zero])
    (by rw [twoC2]; exact mul_add_le_mul hnext)) (Seq.nil ?_)
  refine ⟨((hf.weaken (by decide)).trans (hf'.weaken (by decide))).put (by decide), ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [write_eq, upd_lt hq, hf' .Ar (by decide), hf .Ar (by decide)]
  · rw [write_ne (by decide), hf' .VA (by decide)]
    exact hva
  · rw [write_ne (by decide)]
    exact hvm
  · rw [write_eq, hf' .mpk (by decide), hf .mpk (by decide)]
    exact matProd_at (read_H hm k) hvm

end AdvancedCryptography.ExpLUT.Red.Key.Sim

end
