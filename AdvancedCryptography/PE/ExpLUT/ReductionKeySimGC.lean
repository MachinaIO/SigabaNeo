import PE.ExpLUT.ReductionKeySimWords

/-!
# The helper matrix for one simulated automorphism

The two helper blocks have the same index. The circuit applies the automorphism to both
and subtracts the ciphertext row from the second row of the public matrix. Its gadget
inverse multiplies the permuted simulation matrix into the next free round block.
-/

set_option maxRecDepth 100000
set_option linter.overlappingInstances false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Sim

open SigabaNeo.Encode

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

variable {D : Dims} {κ : ℕ} {C : Consts} {F₀ : String → List ℕ}
  {env : String → ℕ} {σ : Mem C.D} {t j : ℕ}

theorem public_H_le (k : Jh D) :
    Arch.oH D + jIdx k * M4 D + M4 D ≤ EncRun.P D κ := by
  have h := mul_add_le_mul (n := M4 D) (jIdx_lt k)
  unfold EncRun.P Arch.od Arch.oAaut Arch.oAin Arch.oA0 Arch.oa
  omega

private theorem cipher_h_le (k : Jh D) :
    Arch.ch D + jIdx k * C2 D + C2 D ≤ Cc D κ := by
  have h := mul_add_le_mul (n := C2 D) (jIdx_lt k)
  unfold Cc Arch.ccm Arch.cc0 Arch.cci Arch.ccb Arch.cca
  omega

private theorem gcRows {H : Mat D} {h : Column D → Rg D} {f g : ℕ → Rg D} {i : ℕ}
    (hH : MatAtK D f 0 (autMat (setting D) i H))
    (hh : ∀ c : Column D, g (colIdx c) = (setting D).E.σ i (h c)) :
    MatAtK D (upd f (C2 D) (C2 D) (fun r ↦ f (C2 D + r) - g r)) 0
      (gcAut (setting D) i H h) := by
  intro a c
  have hf := hH a c
  have hc := c_lt (D := D) c
  simp only [gcAut, Matrix.of_apply, autMat, Matrix.map_apply, zero_add] at hf ⊢
  fin_cases a
  · simp only [Fin.zero_eta, zero_mul, zero_add] at hf ⊢
    rw [upd_lt hc, hf]
    simp
  · simp only [Fin.mk_one, one_mul, ite_true] at hf ⊢
    rw [upd_in _ _ hc, hf, hh]

private def gcSub (C : Consts) : Node :=
  .call ⟨RSub, RSub.tm⟩ [z C "C2", z C "N", z C "K"]
    [refK .Gc (addr C (z C "C2")), refK .g2] [refK .Gc (addr C (z C "C2"))]

private theorem stepGCSub :
    Step C F₀ env (gcSub C) σ
      (write σ .Gc (C2 C.D) (C2 C.D) fun r ↦ σ .Gc (C2 C.D + r) - σ .g2 r) := by
  apply Step.of_out
  intro A k a s F hr _
  have hl : C2 C.D + C2 C.D ≤ KB.Gc.len C.D C.κ := by
    rw [← two_mul, twoC2]
    exact le_rfl
  exact ko_RSub (b0 := .Gc) (b1 := .g2) (bo := .Gc)
    (n := C2 C.D) (o0 := C2 C.D) (o1 := 0) (oo := C2 C.D)
    (i0 := addr C (z C "C2")) (i1 := origin) (io := addr C (z C "C2"))
    (ps := [z C "C2", z C "N", z C "K"]) (fun r ↦ σ .Gc (C2 C.D + r)) (σ .g2) hr
    (by simIx) (by simIx) hl (by simIx) (by rw [zero_add]; exact le_rfl) (by simIx) hl
    (fun _ _ ↦ rfl) (by intro r _; rw [zero_add])

private theorem gcRead (ht : env "t" = t) (htb : t < C.D.b)
    {m : MPKt C.D C.κ} {ct : CTt C.D C.κ}
    (hm : ListAt C.D (σ .mpk) (mpkList m)) (hct : ListAt C.D (σ .ct) (ctList ct)) :
    Seq C F₀ env [auto C (z C "M4") expT (refK .mpk (helper C "oH" invK)) .Gc,
        auto C (z C "C2") expT (refK .ct (helper C "ch" invK)) .g2, gcSub C, gi C .Gc .VC]
      σ (fun τ ↦ Frame σ τ [.Gc, .g2, .VC] ∧
        GAt C.D (τ .VC) (gcAut (setting C.D) ((setting C.D).idx (2 ^ t))
          (m.H (⟨t, htb⟩, 1)) (ct.h (⟨t, htb⟩, 1)))) := by
  let k : Jh C.D := (⟨t, htb⟩, 1)
  have hk : jIdx k = 2 * t + 1 := by simp [jIdx, k, Nat.mul_comm]
  have he : ∀ a, expT.eval a env = 2 ^ t := by intro; simp only [expT, Size.eval, ht]
  refine Seq.step (stepAuto (x := .mpk) (dst := .Gc) (n := M4 C.D)
    (ox := Arch.oH C.D + jIdx k * M4 C.D) (by intro; simIx) he
    (by intro; simp [Index.eval, helper, addr, Size.eval, z, invK, fwd, ht, hk,
      oe_oH, oe_N, oe_M4]) (public_H_le k) le_rfl) ?_
  refine Seq.step (stepAuto (x := .ct) (dst := .g2) (n := C2 C.D)
    (ox := Arch.ch C.D + jIdx k * C2 C.D) (by intro; simIx) he
    (by intro; simp [Index.eval, helper, addr, Size.eval, z, invK, fwd, ht, hk,
      oe_ch, oe_N, oe_C2]) (cipher_h_le k) le_rfl) ?_
  refine Seq.step stepGCSub ?_
  refine Seq.step (stepGI (x := .Gc) (dst := .VC) le_rfl le_rfl) (Seq.nil ?_)
  refine ⟨(((Frame.refl.put (by decide)).put (by decide)).put (by decide)).put (by decide), ?_⟩
  rw [write_eq]
  apply gAt_write
  rw [write_eq, write_ne (by decide), write_eq, write_eq, write_ne (by decide)]
  apply gcRows
  · intro a c
    refine (upd_in _ _ (matEntry_lt (D := C.D) a c)).trans ?_
    exact congrArg ((setting C.D).E.σ ((setting C.D).idx (2 ^ t))) (read_H hm k a c)
  · intro c
    rw [upd_all _ _ _ (c_lt c), write_ne (by decide), read_h hct k c]

/-- The next block is filled without overwriting any of the preceding blocks. -/
theorem seqGC {R : RMat C.D} {m : MPKt C.D C.κ} {ct : CTt C.D C.κ}
    (ht : env "t" = t) (hj : env "j" = j) (htb : t < C.D.b) (hj' : j < 2 ^ t)
    (hm : ListAt C.D (σ .mpk) (mpkList m)) (hct : ListAt C.D (σ .ct) (ctList ct))
    (hp : SimAt C.D (σ .Rp) 0 R) :
    Seq C F₀ env (gcSeg C) σ (fun τ ↦ Frame σ τ [.Gc, .g2, .VC, .Rr] ∧
      (∀ q < (2 ^ t + j) * nR C.D, τ .Rr q = σ .Rr q) ∧
      SimAt C.D (τ .Rr) ((2 ^ t + j) * nR C.D)
        (R * (setting C.D).ginv (gcAut (setting C.D) ((setting C.D).idx (2 ^ t))
          (m.H (⟨t, htb⟩, 1)) (ct.h (⟨t, htb⟩, 1))))) := by
  have hnext : 2 ^ t + j < 2 ^ C.D.b := by
    have h := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) htb
    rw [pow_succ] at h
    omega
  refine Seq.append (ns := [matProd C (z C "nL") (refK .Rp) (refK .VC)
    (refK .Rr (addr C (nextBlock C "nR")))]) (gcRead ht htb hm hct) ?_
  rintro τ ⟨hf, hg⟩
  refine Seq.step (stepMatProd (x := .Rp) (y := .VC) (dst := .Rr) (m := nL C.D)
    (ox := 0) (oo := (2 ^ t + j) * nR C.D) (by intro; simIx)
    (by intro; simIx) (by rw [zero_add]; exact le_rfl) le_rfl
    (by intro; simp only [Index.eval, Size.eval, addr, nextBlock, expT, z, ht, hj, oe_N,
      oe_nR, List.map_nil, List.sum_nil, add_zero]) (mul_add_le_mul hnext)) (Seq.nil ?_)
  refine ⟨(hf.weaken (by decide)).put (by decide), ?_, ?_⟩
  · intro q hq
    rw [write_eq, upd_lt hq, hf .Rr (by decide)]
  · rw [write_eq, hf .Rp (by decide)]
    exact simProd_at hp hg

end AdvancedCryptography.ExpLUT.Red.Key.Sim

end
