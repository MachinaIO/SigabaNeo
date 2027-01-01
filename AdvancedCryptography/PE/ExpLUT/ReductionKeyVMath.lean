import PE.ExpLUT.ReductionKeyVIdx

/-!
# The matrices `V_j` in buffers: the algebra

The facts about the encodings (`SimAt`, `VAt`) that the run of `vSeg` (`PE.ExpLUT.ReductionKeyV`)
needs, over abstract dimensions `D`:

* `mm_row`: an entry of the product `MatMulT` of a row-major block with the decomposition
  `GInvT` of a matrix `[Y; 0]` is the entry of the product with `ginvTop Y`;
* `jη_eq`: the entries of `jη` along the row map `lIdx`;
* `diag_iff`: the positions `X 2K + c (2K + 1)` of a diagonal, in row-major order;
* `vAt_vOne`, `vAt_vStep`: the encodings of `vOne` and of `vStep` from the entries.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key

open SigabaNeo.Encode

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Matrix
open Arch Dim Arch.EncRun Oracle

variable {D : Dims}

/-! ### Digits -/

theorem digit_eq (y : Rg D) (i : Fin D.K) : (setting D).D.d y i = binaryDigit y i := rfl

theorem binaryDigit_zero' (i : ℕ) : binaryDigit (0 : Rg D) i = 0 := by
  ext j
  simp [coeffs_binaryDigit]

/-- The second row of the input to `GInvT` stays zero throughout the rounds. -/
def VZeroRow (D : Dims) (f : ℕ → Rg D) : Prop := ∀ u < C2 D, f (C2 D + u) = 0

theorem v_ginv_top {f : ℕ → Rg D} {Y : Col (setting D).τ → Rg D}
    (hy : ∀ c : Col D.K, f (colIdx c) = Y c) (hz : VZeroRow D f) (c x : Col D.K) :
    ginvF D f (colIdx c * C2 D + colIdx x) = ginvTop (S := setting D) Y x c := by
  have hx : colIdx x / D.K = x.1 := Arch.colIdx_div x
  rw [ginvF, colOffset_modK, colOffset_div, colOffset_mod, hx]
  change binaryDigit (f (x.1.val * C2 D + colIdx c)) x.2 =
    if x.1 = 0 then (setting D).D.d (Y c) x.2 else 0
  split_ifs with h
  · rw [h, Fin.val_zero, Nat.zero_mul, Nat.zero_add, hy]
    rfl
  · have he : x.1.val = 1 := by omega
    rw [he, Nat.one_mul, hz _ (colIdx_lt c)]
    exact binaryDigit_zero' _

/-- The helper selected by the round is the forward helper, the first of each pair. -/
abbrev vHo (D : Dims) (t : ℕ) := Arch.oH D + 2 * t * M4 D

theorem vHo_le {t : ℕ} (ht : t < D.b) (κ : ℕ) :
    vHo D t + C2 D ≤ EncRun.P D κ := by
  have hh := mul_add_le_mul (n := M4 D) (show 2 * t < J2 D by unfold J2; omega)
  have hm : C2 D ≤ M4 D := by unfold C2 M4; omega
  unfold vHo EncRun.P Arch.od Arch.oAaut Arch.oAin Arch.oA0 Arch.oa
  omega

theorem vAut_col {κ : ℕ} {mpk : MPKt D κ} {f : ℕ → Rg D} (hf : ListAt D f (mpkList mpk))
    (t : Fin (setting D).b) (j : Fin (setting D).E.W) (c : Col D.K) :
    sigmaE D.N D.K (2 ^ D.b) (expOf (2 ^ D.b) j 0) (f (vHo D t + colIdx c)) =
      ((setting D).E.σ ((setting D).idx j) ∘ h1Of mpk ((helperMap D).fwd t)) c := by
  have ht : t.val < D.b := t.isLt
  have hc : vHo D t + colIdx c < (mpkList mpk).length := by
    have hb := mul_add_le_mul (n := M4 D) (show 2 * t.val < J2 D by unfold J2; omega)
    have hlt := colIdx_lt c
    rw [length_mpkList]
    simp only [vHo, Arch.oH, nMPK, BC, M4, C2, J2] at hb hlt ⊢
    omega
  have he : (mpkList mpk).getD (vHo D t + colIdx c) 0 =
      h1Of mpk ((helperMap D).fwd t) c := by
    have h := getD_mpkList_H mpk (t, 0) 0 c
    simp only [jIdx, Fin.val_zero, Nat.zero_mul, Nat.add_zero, Nat.mul_comm t.val 2] at h
    exact h
  rw [hf _ hc, he]
  exact (sigma_idx D j (h1Of mpk ((helperMap D).fwd t) c)).symm

/-! ### Diagonal updates -/

section Diagonal

variable {f g g' : ℕ → Rg D} {o a n : ℕ} {φ : Rg D → Rg D}

/-- Exactly the first `n` diagonal entries of a square block starting at `o` have been
transformed by `φ`. -/
def VDiag (D : Dims) (o n : ℕ) (φ : Rg D → Rg D) (f g : ℕ → Rg D) : Prop :=
  (∀ i < n, g (o + i * (C2 D + 1)) = φ (f (o + i * (C2 D + 1)))) ∧
  ∀ r, (∀ i < n, r ≠ o + i * (C2 D + 1)) → g r = f r

theorem vDiag_zero : VDiag D o 0 φ f f :=
  ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i), fun _ _ ↦ rfl⟩

theorem vDiag_succ (hd : VDiag D o n φ f g)
    (hn : g' (o + n * (C2 D + 1)) = φ (g (o + n * (C2 D + 1))))
    (ho : ∀ r, r ≠ o + n * (C2 D + 1) → g' r = g r) : VDiag D o (n + 1) φ f g' := by
  have hlt (i : ℕ) (hi : i < n) : o + i * (C2 D + 1) < o + n * (C2 D + 1) :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hi (Nat.succ_pos _)) _
  constructor
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [ho _ (hlt i hi).ne, hd.1 _ hi]
    · rw [hn, hd.2 _ (fun j hj ↦ (hlt j hj).ne')]
  · intro r hr
    rw [ho _ (hr n (Nat.lt_succ_self _)), hd.2 _ (fun j hj ↦ hr j (Nat.lt_succ_of_lt hj))]

theorem vDiag_before (hd : VDiag D o n φ f g) {r : ℕ} (hr : r < o) : g r = f r :=
  hd.2 r fun _ _ ↦ by omega

theorem diag_iff {r i c : ℕ} (hc : c < C2 D) (hi : i < C2 D) :
    o + (r * C2 D + c) = o + a * C2 D + i * (C2 D + 1) ↔ r = a + i ∧ c = i := by
  rw [show o + a * C2 D + i * (C2 D + 1) = o + ((a + i) * C2 D + i) by ring]
  rw [Nat.add_right_inj]
  exact ⟨row_col_eq hc hi, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

theorem vDiag_at (hd : VDiag D (o + a * C2 D) (C2 D) φ f g)
    (r c : ℕ) (hc : c < C2 D) :
    g (o + (r * C2 D + c)) =
      if r = a + c then φ (f (o + (r * C2 D + c))) else f (o + (r * C2 D + c)) := by
  split_ifs with h
  · rw [(diag_iff (o := o) hc hc).mpr ⟨h, rfl⟩]
    exact hd.1 _ hc
  · refine hd.2 _ fun i hi he ↦ h ?_
    obtain ⟨hr, hci⟩ := (diag_iff hc hi).mp he
    rw [hr, hci]

theorem vDiag_lt {i : ℕ} (hi : i < C2 D) (ha : a + i < nLp D) :
    o + a * C2 D + i * (C2 D + 1) < o + nV D := by
  rw [← (diag_iff hi hi).mpr ⟨rfl, rfl⟩]
  exact Nat.add_lt_add_left (mul_add_lt_mul ha hi) _

end Diagonal

/-! ### Blocks of the stack of matrices -/

/-- The first row of the block for a helper in the simulation matrix. -/
def ηRow (D : Dims) (i : Fin (setting D).E.W) (k : Jh D) : ℕ :=
  2 ^ D.b * D.mb + (i.val * J2 D + jIdx k) * C2 D

theorem ηRow_lt (i : Fin (setting D).E.W) (k : Jh D) {c : ℕ} (hc : c < C2 D) :
    ηRow D i k + c < nL D := by
  rw [ηRow, nL, Nat.add_assoc]
  exact Nat.add_lt_add_left
    (mul_add_lt_mul (mul_add_lt_mul (show i.val < 2 ^ D.b from i.isLt) (jIdx_lt k)) hc) _

theorem nR_le_nV : nR D ≤ nV D :=
  Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem nV_le_stack : nV D ≤ 2 ^ D.b * nV D :=
  Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

theorem v_bot_lt (r c : Col D.K) :
    (nL D + colIdx r) * C2 D + colIdx c < nV D :=
  mul_add_lt_mul (Nat.add_lt_add_left (colIdx_lt r) _) (colIdx_lt c)

theorem vAt_congr {f g : ℕ → Rg D} {o : ℕ} {V : VMat (Wb D) (Jh D) (setting D)}
    (hv : VAt D f o V) (he : ∀ r < nV D, g (o + r) = f (o + r)) : VAt D g o V := by
  constructor
  · intro l c
    exact (he _ ((mul_add_lt_mul (lIdx_lt l) (colIdx_lt c)).trans_le nR_le_nV)).trans (hv.1 l c)
  · intro r c
    exact (he _ (v_bot_lt r c)).trans (hv.2 r c)

theorem vAt_vOne {f g ρ : ℕ → Rg D} {Rh : SimMat (Wb D) (Jh D) (setting D)}
    (hz : ZeroAt D f (nV D)) (hd : VDiag D (nR D) (C2 D) (fun _ ↦ 1) f g)
    (hr : SimAt D ρ 0 Rh) :
    VAt D (upd g 0 (nR D) (fun r ↦ g r - ρ r)) 0 (vOne Rh) := by
  constructor
  · intro l c
    have hlt : lIdx D l * C2 D + colIdx c < nR D := mul_add_lt_mul (lIdx_lt l) (colIdx_lt c)
    have he := hr l c
    rw [Nat.zero_add] at he
    rw [upd_in _ _ hlt, vDiag_before hd hlt, hz _ (hlt.trans_le nR_le_nV), he, zero_sub]
    rfl
  · intro r c
    have hd' : VDiag D (0 + nL D * C2 D) (C2 D) (fun _ ↦ 1) f g := by
      rw [Nat.zero_add]
      exact hd
    have hlo : nR D ≤ (nL D + colIdx r) * C2 D + colIdx c := by
      rw [Nat.add_mul, nR]
      omega
    have hc : colIdx c < C2 D := colIdx_lt c
    rw [upd_out _ _ (Or.inr (Nat.add_le_add_left hlo _)), vDiag_at hd' _ _ hc]
    have h0 : f ((nL D + colIdx r) * C2 D + colIdx c) = 0 := hz _ (v_bot_lt r c)
    change _ = (1 : Matrix (Col (setting D).τ) (Col (setting D).τ) (Rg D)) r c
    rw [Matrix.one_apply, Nat.zero_add, h0]
    have hi : colIdx r = colIdx c ↔ r = c := (colIdx_injective (D := D)).eq_iff
    simp only [Nat.add_right_inj, hi]

theorem vAt_vStep {f g m h : ℕ → Rg D} {src dst : ℕ}
    {V : VMat (Wb D) (Jh D) (setting D)} {H : Jh D → Col (setting D).τ → Rg D}
    {i : Fin (setting D).E.W} {k : Jh D} (hv : VAt D f src V)
    (hg : ∀ c x : Col D.K, g (colIdx c * C2 D + colIdx x) =
      ginvTop (S := setting D) ((setting D).E.σ ((setting D).idx i) ∘ H k) x c)
    (hm : ∀ r < nV D, m (dst + r) =
      mmF D (C2 D) (C2 D) (fun p ↦ f (src + p)) g r)
    (hd : VDiag D (dst + ηRow D i k * C2 D) (C2 D) (· - 1) m h) :
    VAt D h dst (vStep H i k V) := by
  let G := ginvTop (S := setting D) ((setting D).E.σ ((setting D).idx i) ∘ H k)
  constructor
  · intro l c
    have hc : colIdx c < C2 D := colIdx_lt c
    have hlt := (mul_add_lt_mul (lIdx_lt l) hc).trans_le nR_le_nV
    have hp := mm_row (D := D) (M := V.1) (G := G) (f := fun p ↦ f (src + p))
      (r := l) (u := lIdx D l) (hv.1 l) hg c
    rw [vDiag_at hd _ _ hc, hm _ hlt]
    erw [hp]
    change _ = (V.1 * G) l c - jη (S := setting D) i k l c
    rw [jη_eq]
    change _ = _ - if lIdx D l = ηRow D i k + colIdx c then 1 else 0
    split_ifs
    · rfl
    · rw [sub_zero]
      rfl
  · intro r c
    have hp := mm_row (D := D) (M := V.2) (G := G) (f := fun p ↦ f (src + p))
      (r := r) (u := nL D + colIdx r) (hv.2 r) hg c
    have hc : colIdx c < C2 D := colIdx_lt c
    have hlt := ηRow_lt i k hc
    rw [vDiag_at hd _ _ hc, ite_eq_right (by omega)]
    erw [hm _ (v_bot_lt r c)]
    exact hp

/-! ### Round invariants -/

section Rounds

variable {H : Jh D → Col (setting D).τ → Rg D}
    {AF : Matrix (Fin 2) (Col (setting D).τ) (Rg D)}
    {Rh : SimMat (Wb D) (Jh D) (setting D)}
    {f g : ℕ → Rg D} {t j : ℕ} {ht : t + 1 ≤ D.b}

/-- A prefix of the stack at a particular round. The inner loop writes the second half
from left to right, so the already completed blocks form a prefix throughout the run. -/
def VBlocks (D : Dims) (H : Jh D → Col (setting D).τ → Rg D)
    (AF : Matrix (Fin 2) (Col (setting D).τ) (Rg D))
    (Rh : SimMat (Wb D) (Jh D) (setting D)) (t : ℕ) (ht : t ≤ D.b) (n : ℕ)
    (f : ℕ → Rg D) : Prop :=
  ∀ j < n, VAt D f (j * nV D) (vRounds (helperMap D) H AF Rh t ht j)

theorem vBlocks_zero (h : VAt D f 0 (vOne Rh)) :
    VBlocks D H AF Rh 0 (Nat.zero_le _) 1 f := by
  intro j hj
  rw [show j = 0 by omega, Nat.zero_mul]
  exact h

theorem vBlocks_start
    (h : VBlocks D H AF Rh t (Nat.le_of_succ_le ht) (2 ^ t) f) :
    VBlocks D H AF Rh (t + 1) ht (2 ^ t) f := by
  intro j hj
  erw [vRounds.eq_2, ite_eq_left hj]
  exact h j hj

theorem vBlocks_source (hj : j < 2 ^ t)
    (h : VBlocks D H AF Rh (t + 1) ht (2 ^ t + j) f) :
    VAt D f (j * nV D) (vRounds (helperMap D) H AF Rh t (Nat.le_of_succ_le ht) j) := by
  have hh := h j (by omega)
  erw [vRounds.eq_2, ite_eq_left hj] at hh
  exact hh

theorem vBlocks_append (hj : j < (setting D).E.W)
    (h : VBlocks D H AF Rh (t + 1) ht (2 ^ t + j) f)
    (he : ∀ r < (2 ^ t + j) * nV D, g r = f r)
    (hn : VAt D g ((2 ^ t + j) * nV D)
      (vStep H ⟨j, hj⟩ ((helperMap D).fwd ⟨t, ht⟩)
        (vRounds (helperMap D) H AF Rh t (Nat.le_of_succ_le ht) j))) :
    VBlocks D H AF Rh (t + 1) ht (2 ^ t + (j + 1)) g := by
  intro i hi
  rw [← Nat.add_assoc] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · exact vAt_congr (h i hi) fun _ hr ↦ he _ (mul_add_lt_mul hi hr)
  · have hidx : Fin.ofNat (setting D).E.W j = ⟨j, hj⟩ :=
      Fin.ext ((Fin.val_ofNat _ _).trans (Nat.mod_eq_of_lt hj))
    erw [vRounds.eq_2, ite_eq_right (by omega), Nat.add_sub_cancel_left, hidx]
    exact hn

end Rounds

end AdvancedCryptography.ExpLUT.Red.Key
