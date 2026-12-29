import PE.ExpLUT.ReductionKeyTrapRun
import PE.ExpLUT.ReductionOracleSelMidOk

/-!
# The public map on both parts of a key

The row computation can use any assembled key. The helper and final blocks read only its
short coordinates. For those blocks we use the algebra of `RunKeyGenC1Math`. The first product
includes all columns of the public matrix, including the gadget columns.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Trap

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

open Samplers Matrix

variable (D : Dims)

theorem head_le : BC D ≤ EncRun.P D κ := by
  unfold EncRun.P EncRun.od EncRun.oAaut EncRun.oAin EncRun.oA0 EncRun.oa EncRun.oH
  omega

theorem helper_le {j : ℕ} (hj : j < J2 D) :
    EncRun.oH D + j * M4 D + C2 D ≤ EncRun.P D κ := by
  have h := le_blk (n := M4 D) hj
  have : C2 D ≤ M4 D := by unfold C2 M4; omega
  unfold EncRun.P EncRun.od EncRun.oAaut EncRun.oAin EncRun.oA0 EncRun.oa
  omega

abbrev hPos (i j : ℕ) := Key.kE D + (i * J2 D + j) * C2 D

theorem hPos_le {i j : ℕ} (hi : i < 2 ^ D.b) (hj : j < J2 D) :
    hPos D i j + C2 D ≤ KC D := by
  have := le_blk (n := C2 D) (lt_blk hi hj)
  unfold hPos KC Key.kL
  omega

theorem tail_add : Key.kE D + tailLen D = KC D := (Nat.add_assoc ..).symm

theorem nLp_add : 2 ^ D.b * D.mb + tailLen D = nLp D := (Nat.add_assoc ..).symm

theorem beta_le {i : ℕ} (hi : i < 2 ^ D.b) :
    i * BC D + D.mb + D.K ≤ KC D := by
  rw [Nat.add_assoc, ← tail_add]
  exact (le_blk hi).trans (Nat.le_add_right _ _)

/-- The public row times the whole block of the key at `i`. -/
def beta (d : Pass) (σ : Registers D) (i : ℕ) : Rg D :=
  dot (BC D) (fun r ↦ KGC1.sg D i (σ .mpk (0 + r))) (σ d.src) (i * BC D)

/-- The public helper term for `(i,k)`. -/
def eta (d : Pass) (σ : Registers D) (i k : ℕ) : Rg D :=
  dot (C2 D) (fun r ↦ KGC1.sg D i (σ .mpk (EncRun.oH D + k * M4 D + r)))
    (σ d.src) (hPos D i k)

/-- Partial sum in one row of the first loop. -/
def row (d : Pass) (σ : Registers D) (i k : ℕ) : Rg D :=
  beta D d σ i + ∑ j ∈ Finset.range k, eta D d σ i j

/-- The gadget term at `(i,t,neg)` before rotating. -/
def gadget (d : Pass) (σ : Registers D) (t neg i : ℕ) : Rg D :=
  dot (C2 D) (σ .g0) (σ d.src) (hPos D i (t * 2 + neg))

def rotation (d : Pass) (σ : Registers D) (t neg i : ℕ) : Rg D :=
  gadget D d σ t neg ((i + 2 ^ D.b - expOf (2 ^ D.b) (2 ^ t) neg % 2 ^ D.b) % 2 ^ D.b)

/-- Partial sum after `t` rounds of the second loop. -/
def reduced (d : Pass) (σ : Registers D) (t i : ℕ) : Rg D :=
  row D d σ i (J2 D) -
    ∑ l ∈ Finset.range t, (rotation D d σ l 0 i + rotation D d σ l 1 i)

/-- Output of the row computation at `i`. -/
def computed (d : Pass) (σ : Registers D) (i : ℕ) : Rg D :=
  reduced D d σ D.b i + if i = 0 then dot (C2 D) (σ .Acur) (σ d.src) (Key.kL D) else 0

variable {D} {κ : ℕ} {m : MPKt D κ} {Fb : BP (Pos κ)} {d : Pass} {σ : Registers D}
  {p : PI D → Rg D} {z : ZI D → Rg D}

theorem pub_read (hm : ListAt D (σ .mpk) (mpkList m)) {q : ℕ} (hq : q < EncRun.P D κ) :
    σ .mpk q = mpkF D m q :=
  hm q (by rw [length_mpkList, nMPK_eq]; exact hq)

theorem beta_eq (Fb : BP (Pos κ)) (hm : ListAt D (σ .mpk) (mpkList m))
    (hk : σ d.src = keyF D (assemble p z)) (r : Fin (setting D).E.W) :
    ∑ x : Fin (setting D).E.W × BCol (Wb D) (setting D).τ,
      keyMat (helperMap D) m Fb r (.inl x) * assemble p z (.inl x) = beta D d σ r := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single r (fun i _ hi ↦ by
    simp only [keyMat, Matrix.of_apply]
    exact Finset.sum_eq_zero fun c _ ↦ by rw [ite_eq_right (Ne.symm hi), zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [keyMat, Matrix.of_apply, ite_true, beta, dot, hk]
  refine Arch.sum_bcol_eq_range (D := D) _ _ fun c ↦ ?_
  have hb : bIdx c < BC D := bIdx_lt c
  have hB : mpkF D m (bIdx c) = m.B 0 c := by
    simpa only [mpkF, lget, Fin.val_zero, Nat.zero_mul, Nat.zero_add] using getD_mpkList_B m 0 c
  have hx : keyF D (assemble p z) (r.val * BC D + bIdx c) = assemble p z (.inl (r, c)) :=
    getD_keyList_B _ r c
  rw [Nat.zero_add, pub_read hm (hb.trans_le (head_le D)), hB, hx, KGC1.σ_bridge]

theorem tail_eq (hk : σ d.src = keyF D (assemble p z)) (q : ℕ) :
    σ d.src (Key.kE D + q) = KGC1.ky D p (Key.kE D + q) := by
  rw [hk]
  exact KGC2.keyF_tail_congr D (assemble p z) (assemble p 0) (fun _ ↦ rfl) q

theorem eta_eq (hm : ListAt D (σ .mpk) (mpkList m))
    (hk : σ d.src = keyF D (assemble p z)) (i j : ℕ) (hj : j < J2 D) :
    eta D d σ i j = KGC1.Yh D m p i j := by
  unfold eta dot KGC1.Yh
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc' := Finset.mem_range.mp hc
  have hq : EncRun.oH D + j * M4 D + c < EncRun.P D κ :=
    lt_of_lt_of_le (Nat.add_lt_add_left hc' _) (helper_le D hj)
  beta_reduce
  rw [pub_read hm hq, hPos, Nat.add_assoc (Key.kE D), tail_eq hk]
  rfl

theorem gadget_eq (hg : ∀ q < C2 D, σ .g0 q = Key.g0F D q)
    (hk : σ d.src = keyF D (assemble p z)) (t neg i : ℕ) :
    gadget D d σ t neg i = KGC1.gv D p neg t i := by
  unfold gadget dot KGC1.gv
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [hg _ (Finset.mem_range.mp hc), hPos, Nat.add_assoc (Key.kE D), tail_eq hk]
  rfl

theorem rot_eq (hg : ∀ q < C2 D, σ .g0 q = Key.g0F D q)
    (hk : σ d.src = keyF D (assemble p z)) (t i : ℕ) :
    rotation D d σ t 0 i + rotation D d σ t 1 i = KGC1.rot D p t i := by
  simp only [rotation, gadget_eq hg hk, KGC1.rot]
  rfl

theorem last_eq (ha : MatAtK D (σ .Acur) 0 (keyPK (helperMap D) m Fb))
    (hk : σ d.src = keyF D (assemble p z)) :
    dot (C2 D) (σ .Acur) (σ d.src) (Key.kL D) = KGC1.Lt D m Fb p := by
  unfold dot KGC1.Lt
  rw [← KGC1.sum_pair 2 D.K, ← KGC1.sum_pair 2 D.K]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h := ha 0 c
  simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add] at h
  have hc : σ .Acur (c.1.val * D.K + c.2) = KGC1.matR D m Fb (c.1.val * D.K + c.2) :=
    h.trans (KGC1.matF_row0 D _ c).symm
  rw [hc, Key.kL, Nat.add_assoc (Key.kE D), tail_eq hk, Nat.mul_assoc (2 ^ D.b)]

/-- The same product implements the short and gadget parts of the public map. -/
theorem computed_eq (hm : ListAt D (σ .mpk) (mpkList m))
    (hg : ∀ q < C2 D, σ .g0 q = Key.g0F D q)
    (ha : MatAtK D (σ .Acur) 0 (keyPK (helperMap D) m Fb))
    (hk : σ d.src = keyF D (assemble p z)) (r : Fin (setting D).E.W) :
    computed D d σ r = (keyMat (helperMap D) m Fb *ᵥ assemble p z) r := by
  symm
  change ∑ c, keyMat (helperMap D) m Fb r c * assemble p z c = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, beta_eq Fb hm hk]
  have he : ∀ q, assemble p z (.inr q) = assemble p (0 : ZI D → Rg D) (.inr q) := fun _ ↦ rfl
  simp only [he]
  rw [KGC1.part2, KGC1.part3, computed, reduced, row, last_eq ha hk]
  have hh : ∑ j ∈ Finset.range (J2 D), eta D d σ r j =
      ∑ j ∈ Finset.range (2 * D.b), KGC1.Yh D m p r j :=
    Finset.sum_congr rfl fun j hj ↦ eta_eq hm hk _ j (Finset.mem_range.mp hj)
  simp only [hh, rot_eq hg hk]
  abel

end AdvancedCryptography.ExpLUT.Red.Key.Trap
