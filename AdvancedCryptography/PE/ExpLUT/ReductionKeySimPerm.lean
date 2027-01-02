import SigabaNeoStd.Circuit.RingOps.Run
import PE.ExpLUT.ReductionKeySimWords

/-!
# Permuting a simulation matrix in `SimAut`

The two `RotBlocks` calls rotate blocks of different lengths. The first region contains
the programming rows and the second contains the helper rows. The final `Aut` applies
the same ring automorphism to every entry of the permuted matrix.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Sim

open SigabaNeo.Encode
open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

section Step

variable {C : Consts} {F₀ : String → List ℕ} {env : String → ℕ} {σ : Mem C.D}

theorem stepRot {d t ox oo : ℕ} {sd : Size} {ix io : Index}
    (ht : env "t" = t) (hd : ∀ k, sd.eval k env = d)
    (hi : ∀ k, ix.eval k env = ox * C.D.N) (hx : ox + 2 ^ C.D.b * d ≤ KB.Rr.len C.D C.κ)
    (ho : ∀ k, io.eval k env = oo * C.D.N) (hb : oo + 2 ^ C.D.b * d ≤ KB.Rp.len C.D C.κ) :
    Step C F₀ env (rot C sd ix io) σ
      (write σ .Rp oo (2 ^ C.D.b * d) (rotEntry (2 ^ C.D.b) d (2 ^ t)
        (fun p ↦ σ .Rr (ox + p)))) := by
  apply Step.of_out
  intro A k a s F hr _
  let ps := [z C "W", .mul sd (z C "N"), z C "K", expT, .const 0]
  have hps : ps.map (·.eval k env) = [2 ^ C.D.b, d * C.D.N, C.D.K, 2 ^ t, 0] := by
    simp only [ps, List.map_cons, List.map_nil, z, expT, Size.eval, oe_W, oe_N, oe_K, hd, ht]
  refine k_call1 (op := ⟨RotBlocks, RotBlocks.tm⟩) (ps := ps) (b0 := .Rr) (bo := .Rp)
    (i0 := ix) (io := io) (c0 := 2 ^ C.D.b * d) (n := 2 ^ C.D.b * d) hr rfl rfl
    (by rw [hps, Nat.mul_assoc]; rfl) (by rw [hps]; rfl) (fun _ ↦ rfl) (by rw [hps]; rfl)
    ?_ (hi k) hx (ho k) hb
  intro cs
  rw [hps]
  exact meaning_RotBlocks_many cs (2 ^ C.D.b) d (2 ^ t) 0 (fun p ↦ σ .Rr (ox + p))

end Step

/-! ### The two regions of the simulation matrix -/

abbrev permBeta (D : Dims) := D.mb * C2 D
abbrev permEta (D : Dims) := J2 D * C2 D * C2 D
abbrev permOffset (D : Dims) := 2 ^ D.b * permBeta D

theorem perm_length (D : Dims) : permOffset D + 2 ^ D.b * permEta D = nR D := by
  simp only [permOffset, permBeta, permEta, nR, nL]
  ring

variable {D : Dims}

theorem perm_inv (e : ℕ) (i : RowId D) :
    (i.val + 2 ^ D.b - e % (2 ^ D.b)) % (2 ^ D.b) =
      ((rotEquiv (S := setting D) e).symm i).val := by
  have h := Nat.mod_lt e (Nat.two_pow_pos D.b)
  have he : (rotEquiv (S := setting D) e).symm i = i - Fin.ofNat (setting D).E.W e := by
    apply (Equiv.symm_apply_eq _).mpr
    exact (sub_add_cancel i (Fin.ofNat (setting D).E.W e)).symm
  rw [he, Fin.val_sub, Fin.val_ofNat, Nat.add_sub_assoc h.le, Nat.add_comm]
  rfl

theorem perm_beta_index (i : RowId D) (w : Wb D) (c : Column D) :
    lIdx D (.inl (i, w)) * C2 D + colIdx c = i.val * permBeta D + (w.val * C2 D + colIdx c) := by
  simp only [lIdx, permBeta]
  ring

theorem perm_eta_index (i : RowId D) (k : Jh D) (x c : Column D) :
    lIdx D (.inr (i, k, x)) * C2 D + colIdx c =
      permOffset D + (i.val * permEta D + ((jIdx k * C2 D + colIdx x) * C2 D + colIdx c)) := by
  simp only [lIdx, permOffset, permBeta, permEta]
  ring

theorem perm_entries {f g : ℕ → Rg D} {o : ℕ} {R : RMat D} (hR : SimAt D f o R)
    (e : ℕ) (l : Row D) (c : Column D) :
    upd (upd g 0 (permOffset D)
        (rotEntry (2 ^ D.b) (permBeta D) e (fun p ↦ f (o + p))))
      (permOffset D) (2 ^ D.b * permEta D)
      (rotEntry (2 ^ D.b) (permEta D) e (fun p ↦ f (o + permOffset D + p)))
      (lIdx D l * C2 D + colIdx c) = R ((rotCEquiv (S := setting D) e).symm l) c := by
  rcases l with ⟨i, w⟩ | ⟨i, k, x⟩
  · have hr : w.val * C2 D + colIdx c < permBeta D := mul_add_lt_mul w.isLt (c_lt c)
    have hb : i.val * permBeta D + (w.val * C2 D + colIdx c) < permOffset D :=
      mul_add_lt_mul (show i.val < 2 ^ D.b from i.isLt) hr
    rw [perm_beta_index, upd_lt hb, upd_all _ _ _ hb, rotEntry_at hr, perm_inv]
    rw [← perm_beta_index]
    exact hR (.inl ((rotEquiv (S := setting D) e).symm i, w)) c
  · have hr : (jIdx k * C2 D + colIdx x) * C2 D + colIdx c < permEta D :=
      mul_add_lt_mul (mul_add_lt_mul (jIdx_lt k) (c_lt x)) (c_lt c)
    have hb := mul_add_lt_mul (show i.val < 2 ^ D.b from i.isLt) hr
    rw [perm_eta_index, upd_in _ _ hb, rotEntry_at hr, perm_inv, Nat.add_assoc o, ← perm_eta_index]
    exact hR (.inr ((rotEquiv (S := setting D) e).symm i, k, x)) c

/-- The two rotations followed by the entrywise automorphism implement `simPerm`. -/
theorem seqPerm {C : Consts} {F₀ : String → List ℕ} {env : String → ℕ} {σ : Mem C.D}
    {R : RMat C.D} {t j : ℕ} (ht : env "t" = t) (hj : env "j" = j)
    (htb : t < C.D.b) (hj' : j < 2 ^ t) (hR : SimAt C.D (σ .Rr) (j * nR C.D) R) :
    Seq C F₀ env (permSeg C) σ (fun τ ↦ Frame σ τ [.Rp] ∧ SimAt C.D (τ .Rp) 0
      (simPerm (2 ^ t) R)) := by
  have hjW := hj'.trans_le (Nat.pow_le_pow_right (by decide) htb.le)
  have hb := mul_add_le_mul (n := nR C.D) hjW
  have hl := perm_length C.D
  unfold permSeg
  refine Seq.step (stepRot (d := permBeta C.D) (ox := j * nR C.D) (oo := 0) ht
    (by intro; simp only [Size.eval, z, oe_mb, oe_C2, permBeta])
    (by intro; simp only [block, addr, Index.eval, Size.eval, z, List.map_nil, List.sum_nil,
      Nat.add_zero, oe_nR, oe_N, hj])
    (by change j * nR C.D + permOffset C.D ≤ 2 ^ C.D.b * nR C.D; omega)
    (by intro; rw [Nat.zero_mul]; rfl) (by change 0 + permOffset C.D ≤ nR C.D; omega)) ?_
  refine Seq.step (stepRot (d := permEta C.D) (ox := j * nR C.D + permOffset C.D)
    (oo := permOffset C.D) ht
    (by intro; simp only [Size.eval, z, oe_J2, oe_C2, permEta])
    (by intro; simp only [addr, Index.eval, Size.eval, z, List.map_nil, List.sum_nil,
      Nat.add_zero, etaBase, oe_W, oe_mb, oe_nR, oe_C2, oe_N, hj, permOffset, permBeta,
      Nat.mul_assoc])
    (by rw [Nat.add_assoc, hl]; exact hb)
    (by intro; simp only [addr, Index.eval, Size.eval, z, List.map_nil, List.sum_nil,
      Nat.add_zero, etaBase, oe_W, oe_mb, oe_C2, oe_N, permOffset, permBeta, Nat.mul_assoc])
    hl.le) ?_
  refine Seq.step (stepAuto (x := .Rp) (dst := .Rp) (n := nR C.D) (p := 2 ^ t) (ox := 0)
    (by intro; simp only [z, Size.eval, oe_nR]) (by intro; simp only [expT, Size.eval, ht])
    (by intro; rw [Nat.zero_mul]; rfl) (by rw [Nat.zero_add]; exact le_rfl) le_rfl)
    (Seq.nil ⟨((Frame.refl.put (by decide)).put (by decide)).put (by decide), ?_⟩)
  intro l c
  have hlt : lIdx C.D l * C2 C.D + colIdx c < nR C.D := mul_add_lt_mul (lIdx_lt l) (c_lt c)
  rw [write_eq, upd_in _ _ hlt, Nat.zero_add, write_eq, write_eq, write_ne (by decide)]
  exact congrArg ((setting C.D).E.σ ((setting C.D).idx (2 ^ t)))
    (perm_entries (g := σ .Rp) hR (2 ^ t) l c)

end AdvancedCryptography.ExpLUT.Red.Key.Sim
