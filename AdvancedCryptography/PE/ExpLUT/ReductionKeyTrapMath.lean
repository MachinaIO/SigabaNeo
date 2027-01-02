import PE.ExpLUT.ReductionKeyTrapRun
import PE.ExpLUT.ReductionOracleSelMidOk

/-!
# The public map on a key

The row computation reads the whole key buffer: the blocks `β_i` with their gadget columns, the
helper blocks and the last columns. Its sums are those of `RunKeyGenC1Math`, so the result is
the product with `keyMat`.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Trap

open SigabaNeo.Encode

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

open Samplers Matrix

variable (D : Dims)

theorem head_le : BC D ≤ EncRun.P D κ := by
  unfold EncRun.P Arch.od Arch.oAaut Arch.oAin Arch.oA0 Arch.oa Arch.oH
  omega

theorem helper_le {j : ℕ} (hj : j < J2 D) :
    Arch.oH D + j * M4 D + C2 D ≤ EncRun.P D κ := by
  have h := mul_add_le_mul (n := M4 D) hj
  have : C2 D ≤ M4 D := by unfold C2 M4; omega
  unfold EncRun.P Arch.od Arch.oAaut Arch.oAin Arch.oA0 Arch.oa
  omega

abbrev hPos (i j : ℕ) := Arch.kE D + (i * J2 D + j) * C2 D

theorem hPos_le {i j : ℕ} (hi : i < 2 ^ D.b) (hj : j < J2 D) :
    hPos D i j + C2 D ≤ KC D := by
  have := mul_add_le_mul (n := C2 D) (mul_add_lt_mul hi hj)
  unfold hPos KC Arch.kL
  omega

theorem tail_add : Arch.kE D + tailLen D = KC D := (Nat.add_assoc ..).symm

theorem nLp_add : 2 ^ D.b * D.mb + tailLen D = nLp D := (Nat.add_assoc ..).symm

theorem beta_le {i : ℕ} (hi : i < 2 ^ D.b) :
    i * BC D + D.mb + D.K ≤ KC D := by
  rw [Nat.add_assoc, ← tail_add]
  exact (mul_add_le_mul hi).trans (Nat.le_add_right _ _)

theorem short_le {i : ℕ} (hi : i < 2 ^ D.b) : i * BC D + D.mb ≤ KC D :=
  (Nat.le_add_right _ _).trans (beta_le D hi)

/-- The public row times the whole block of the key at `i`. -/
def beta (σ : Registers D) (i : ℕ) : Rg D :=
  dot (BC D) (fun r ↦ KGC1.sg D i (σ .mpk (0 + r))) (σ .key) (i * BC D)

/-- The public helper term for `(i,k)`. -/
def eta (σ : Registers D) (i k : ℕ) : Rg D :=
  dot (C2 D) (fun r ↦ KGC1.sg D i (σ .mpk (Arch.oH D + k * M4 D + r)))
    (σ .key) (hPos D i k)

/-- Partial sum in one row of the first loop. -/
def row (σ : Registers D) (i k : ℕ) : Rg D :=
  beta D σ i + ∑ j ∈ Finset.range k, eta D σ i j

/-- The gadget term at `(i,t,neg)` before rotating. -/
def gadget (σ : Registers D) (t neg i : ℕ) : Rg D :=
  dot (C2 D) (σ .g0) (σ .key) (hPos D i (t * 2 + neg))

def rotation (σ : Registers D) (t neg i : ℕ) : Rg D :=
  gadget D σ t neg ((i + 2 ^ D.b - expOf (2 ^ D.b) (2 ^ t) neg % 2 ^ D.b) % 2 ^ D.b)

/-- Partial sum after `t` rounds of the second loop. -/
def reduced (σ : Registers D) (t i : ℕ) : Rg D :=
  row D σ i (J2 D) -
    ∑ l ∈ Finset.range t, (rotation D σ l 0 i + rotation D σ l 1 i)

/-- Output of the row computation at `i`. -/
def computed (σ : Registers D) (i : ℕ) : Rg D :=
  reduced D σ D.b i + if i = 0 then dot (C2 D) (σ .Acur) (σ .key) (Arch.kL D) else 0

variable {D} {κ : ℕ} {m : MPKt D κ} {Fb : BP (Pos κ)} {σ : Registers D} {k : Keyt D}

theorem pub_read (hm : ListAt D (σ .mpk) (mpkList m)) {q : ℕ} (hq : q < EncRun.P D κ) :
    σ .mpk q = mpkF D m q :=
  hm q (by rw [length_mpkList, nMPK_eq]; exact hq)

theorem beta_eq (hm : ListAt D (σ .mpk) (mpkList m)) (hk : σ .key = keyF D k) (i : ℕ) :
    beta D σ i = KGC1.Yb D m k i := by
  unfold beta dot KGC1.Yb
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hq : c < EncRun.P D κ := (Finset.mem_range.mp hc).trans_le (head_le D)
  beta_reduce
  rw [Nat.zero_add, pub_read hm hq, hk]
  rfl

theorem eta_eq (hm : ListAt D (σ .mpk) (mpkList m)) (hk : σ .key = keyF D k) (i j : ℕ)
    (hj : j < J2 D) : eta D σ i j = KGC1.Yh D m k i j := by
  unfold eta dot KGC1.Yh
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc' := Finset.mem_range.mp hc
  have hq : Arch.oH D + j * M4 D + c < EncRun.P D κ :=
    lt_of_lt_of_le (Nat.add_lt_add_left hc' _) (helper_le D hj)
  beta_reduce
  rw [pub_read hm hq, hPos, Nat.add_assoc (Arch.kE D), hk]
  rfl

theorem gadget_eq (hg : ∀ q < C2 D, σ .g0 q = Key.g0F D q) (hk : σ .key = keyF D k)
    (t neg i : ℕ) : gadget D σ t neg i = KGC1.gv D k neg t i := by
  unfold gadget dot KGC1.gv
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [hg _ (Finset.mem_range.mp hc), hPos, Nat.add_assoc (Arch.kE D), hk]
  rfl

theorem rot_eq (hg : ∀ q < C2 D, σ .g0 q = Key.g0F D q) (hk : σ .key = keyF D k) (t i : ℕ) :
    rotation D σ t 0 i + rotation D σ t 1 i = KGC1.rot D k t i := by
  simp only [rotation, gadget_eq hg hk, KGC1.rot]
  rfl

theorem last_eq (ha : MatAtK D (σ .Acur) 0 (keyPK (helperMap D) m Fb))
    (hk : σ .key = keyF D k) :
    dot (C2 D) (σ .Acur) (σ .key) (Arch.kL D) = KGC1.Lt D m Fb k := by
  unfold dot KGC1.Lt
  rw [← KGC1.sum_pair 2 D.K, ← KGC1.sum_pair 2 D.K]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h := ha 0 c
  simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add] at h
  have hc : σ .Acur (c.1.val * D.K + c.2) = KGC1.matR D m Fb (c.1.val * D.K + c.2) :=
    h.trans (KGC1.matF_row0 D _ c).symm
  rw [hc, Arch.kL, Nat.add_assoc (Arch.kE D), hk, Nat.mul_assoc (2 ^ D.b)]
  rfl

/-- The row computation implements the public map on every column of the key. -/
theorem computed_eq (hm : ListAt D (σ .mpk) (mpkList m))
    (hg : ∀ q < C2 D, σ .g0 q = Key.g0F D q)
    (ha : MatAtK D (σ .Acur) 0 (keyPK (helperMap D) m Fb))
    (hk : σ .key = keyF D k) (r : Fin (setting D).E.W) :
    computed D σ r = (keyMat (helperMap D) m Fb *ᵥ k) r := by
  symm
  change ∑ c, keyMat (helperMap D) m Fb r c * k c = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  refine (congrArg₂ (· + ·) (KGC1.part1 D m Fb k r)
    (congrArg₂ (· + ·) (KGC1.part2 D m Fb k r) (KGC1.part3 D m Fb k r))).trans ?_
  rw [computed, reduced, row, last_eq ha hk, beta_eq hm hk]
  have hh : ∑ j ∈ Finset.range (J2 D), eta D σ r j =
      ∑ j ∈ Finset.range (2 * D.b), KGC1.Yh D m k r j :=
    Finset.sum_congr rfl fun j hj ↦ eta_eq hm hk _ j (Finset.mem_range.mp hj)
  simp only [hh, rot_eq hg hk]
  abel

end AdvancedCryptography.ExpLUT.Red.Key.Trap
