import PE.ExpLUT.ReductionKeyTrapDec
import PE.ExpLUT.ReductionKeyTrapAccum

/-!
# Adding the trapdoor correction

The first loop accumulates the correction in the dense layout. The next loop adds it to the
short coordinates of each block and keeps the gadget columns of the perturbation. A final
addition covers the contiguous tail.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Trap

open SigabaNeo.Encode

open SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle


open Samplers Matrix

variable {D : Dims} {C : Consts} {env : String → ℕ} {σ τ : Registers C.D}
  {p : Keyt C.D} {t : PI C.D → Rg C.D}

/-- The key with the correction `t` on its short coordinates. -/
def corrected (D : Dims) (p : Keyt D) (t : PI D → Rg D) : Keyt D :=
  fun x ↦ p x + assemble t 0 x

theorem shortKey {p : Keyt D} {t : PI D → Rg D} {i w : ℕ} (hi : i < 2 ^ D.b) (hw : w < D.mb) :
    keyF D p (i * BC D + w) + t (.inl (⟨i, hi⟩, ⟨w, hw⟩)) =
      keyF D (corrected D p t) (i * BC D + w) := by
  rw [key_short D p hi hw, key_short D _ hi hw]
  rfl

theorem gadKey {p : Keyt D} {t : PI D → Rg D} {i c : ℕ} (hi : i < 2 ^ D.b) (hc : c < D.K) :
    keyF D p (i * BC D + D.mb + c) = keyF D (corrected D p t) (i * BC D + D.mb + c) := by
  rw [key_gad D p hi hc, key_gad D _ hi hc]
  exact (add_zero _).symm

theorem corrected_tail (p : Keyt D) (t : PI D → Rg D) (q : Tail D) :
    corrected D p t (.inr q) = p (.inr q) + t (.inr q) := rfl

/-- The first `i` blocks hold the corrected key and the rest holds the perturbation. -/
def ShiftInv (σ : Registers D) (p : Keyt D) (t : PI D → Rg D) (i : ℕ) (τ : Registers D) : Prop :=
  Except .key σ τ ∧
    ∀ r < KC D, τ .key r = if r < i * BC D then keyF D (corrected D p t) r else keyF D p r

theorem shiftStep (ht : ∀ x, σ .Tx (pPos C.D x) = t x)
    {i : ℕ} (hi : i < 2 ^ C.D.b) (h : ShiftInv σ p t i τ) :
    ∃ υ, Step C (shiftBody C) (bindVar env "i" i) τ υ ∧ ShiftInv σ p t (i + 1) υ := by
  obtain ⟨hu, hy⟩ := h
  have hk : i * BC C.D + C.D.mb ≤ KC C.D := short_le C.D hi
  have hx : i * C.D.mb + C.D.mb ≤ nLp C.D := by
    rw [← nLp_add]
    exact (mul_add_le_mul hi).trans (Nat.le_add_right _ _)
  have he : (i + 1) * BC C.D = i * BC C.D + C.D.mb + C.D.K := by
    rw [Nat.succ_mul, Nat.add_assoc, BC]
  refine stepWrite (stepAdd (b0 := .key) (b1 := .Tx) (bo := .key) (m := C.D.mb)
    (o0 := i * BC C.D) (o1 := i * C.D.mb) (oo := i * BC C.D)
    (by intro; trap_sizes) (by intro; trap_idx) hk (by intro; trap_idx) hx
    (by intro; trap_idx) hk) fun υ f1 v1 ↦ ?_
  refine ⟨fun b hb ↦ (f1 b hb).trans (hu b hb), fun r hr ↦ ?_⟩
  by_cases lo : r < i * BC C.D
  · rw [v1, upd_lt lo, hy r hr, ite_eq_left lo, ite_eq_left (by omega)]
  by_cases high : (i + 1) * BC C.D ≤ r
  · rw [v1, upd_out _ _ (by omega), hy r hr, ite_eq_right lo, ite_eq_right (by omega)]
  rw [ite_eq_left (by omega)]
  by_cases hb : r < i * BC C.D + C.D.mb
  · obtain ⟨w, hw, rfl⟩ : ∃ w < C.D.mb, r = i * BC C.D + w :=
      ⟨r - i * BC C.D, by omega, by omega⟩
    have hT : σ .Tx (i * C.D.mb + w) = t (.inl (⟨i, hi⟩, ⟨w, hw⟩)) :=
      ht (.inl (⟨i, hi⟩, ⟨w, hw⟩))
    rw [v1, upd_in _ _ hw, hy _ hr, ite_eq_right lo, hu .Tx (by decide), hT]
    exact shortKey hi hw
  · obtain ⟨c, hc, rfl⟩ : ∃ c < C.D.K, r = i * BC C.D + C.D.mb + c :=
      ⟨r - (i * BC C.D + C.D.mb), by omega, by omega⟩
    rw [v1, upd_out _ _ (by omega), hy _ hr, ite_eq_right lo]
    exact gadKey hi hc

theorem shiftTail (ht : ∀ x, σ .Tx (pPos C.D x) = t x)
    (h : ShiftInv σ p t (2 ^ C.D.b) τ) :
    Step C (add C (tailSize C) (offset C .key (oc C "kE"))
      (offset C .Tx (.mul (oc C "W") (oc C "mb"))) (offset C .key (oc C "kE"))) env τ
      (Function.update τ .key (keyF C.D (corrected C.D p t))) := by
  obtain ⟨hu, hy⟩ := h
  refine Step.replace (stepAdd (b0 := .key) (b1 := .Tx) (bo := .key) (m := tailLen C.D)
    (o0 := Arch.kE C.D) (o1 := 2 ^ C.D.b * C.D.mb) (oo := Arch.kE C.D)
    (by intro; trap_sizes) (by intro; trap_idx) (tail_add C.D).le (by intro; trap_idx)
    (nLp_add C.D).le (by intro; trap_idx) (tail_add C.D).le) ?_
  have hlo : ∀ r < Arch.kE C.D, r < KC C.D →
      upd (τ .key) (Arch.kE C.D) (tailLen C.D)
        (fun r ↦ τ .key (Arch.kE C.D + r) + τ .Tx (2 ^ C.D.b * C.D.mb + r)) r =
      keyF C.D (corrected C.D p t) r := by
    intro r hr hr'
    rw [upd_lt hr, hy r hr', ite_eq_left hr]
  refine key_cases C.D (fun i hi w hw ↦ ?_) (fun i hi c hc ↦ ?_) (fun q ↦ ?_)
  · have h1 : i * BC C.D + w < Arch.kE C.D := mul_add_lt_mul hi (Nat.lt_add_right _ hw)
    exact hlo _ h1 (by rw [← tail_add]; omega)
  · have h1 : i * BC C.D + C.D.mb + c < Arch.kE C.D := by
      rw [Nat.add_assoc]
      exact mul_add_lt_mul hi (Nat.add_lt_add_left hc _)
    exact hlo _ h1 (by rw [← tail_add]; omega)
  · have hpos := tailPos_lt C.D q
    have hT : σ .Tx (2 ^ C.D.b * C.D.mb + tailPos C.D q) = t (.inr q) := ht (.inr q)
    rw [upd_in _ _ hpos, hy _ (by rw [← tail_add]; exact Nat.add_lt_add_left hpos _),
      ite_eq_right (show ¬ Arch.kE C.D + tailPos C.D q < 2 ^ C.D.b * BC C.D from
        Nat.not_lt.mpr (Nat.le_add_right _ _)),
      key_tail, key_tail, hu .Tx (by decide), hT]
    exact (corrected_tail p t q).symm

def accRegsKey : List KB := .key :: accRegs

/-- The loops that add an accumulated correction to the short coordinates. -/
def shiftEnd (C : Consts) : List Node := [
  .loop "i" (oc C "W") (shiftBody C),
  add C (tailSize C) (offset C .key (oc C "kE"))
    (offset C .Tx (.mul (oc C "W") (oc C "mb"))) (offset C .key (oc C "kE"))]

theorem shiftEndRun (hk : σ .key = keyF C.D p) (ht : ∀ x, σ .Tx (pPos C.D x) = t x) :
    ∃ τ, Runs C (shiftEnd C) env σ τ ∧ Except .key σ τ ∧
      τ .key = keyF C.D (corrected C.D p t) := by
  unfold shiftEnd
  have hi : ShiftInv σ p t 0 σ :=
    ⟨fun _ _ ↦ rfl, fun r _ ↦ by rw [Nat.zero_mul, ite_eq_right (Nat.not_lt_zero r), hk]⟩
  refine runsStep (loopW (body := shiftBody C) (I := ShiftInv σ p t) hi
    (fun _ hi _ h ↦ shiftStep ht hi h)) fun σ2 h2 ↦ ?_
  refine runsWrite (shiftTail ht h2) fun σ3 f3 v3 ↦ ?_
  exact runsEnd ⟨fun b hb ↦ (f3 b hb).trans (h2.1 b hb), v3⟩

/-- The accumulation and the additions leave the perturbation plus the product of the
simulated trapdoor with the gadget digits. -/
theorem shiftRun {m : MPKt C.D C.κ} {Fb : BP (Pos C.κ)}
    {Rh : SimMat (Wb C.D) (Jh C.D) (setting C.D)} {z : ZI C.D → Rg C.D}
    (hv : VBlocks C.D m Fb Rh (σ .Vr)) (hz : σ .zk = zF C.D z)
    (ht : ZeroAt C.D (σ .Tx) (nLp C.D)) (h0 : ZeroAt C.D (σ .up) (C2 C.D))
    (hk : σ .key = keyF C.D p) :
    ∃ τ, Runs C (shift C) env σ τ ∧ Keeps accRegsKey σ τ ∧
      τ .key = keyF C.D (p + (MP12.simulator C.D m Fb Rh *ᵥ z : Keyt C.D)) := by
  obtain ⟨σ1, e, f1, v1⟩ := accRun (env := env) hv hz ht h0
  have hk1 : σ1 .key = keyF C.D p := (f1 .key (by decide)).trans hk
  obtain ⟨σ2, e', f2, v2⟩ := shiftEndRun (env := env) hk1 v1
  refine ⟨σ2, e.cons e', ?_, ?_⟩
  · intro b hb
    simp only [accRegsKey, List.mem_cons, not_or] at hb
    rw [f2 b hb.1, f1 b (by simpa only [accRegs, List.mem_cons] using hb.2)]
  · rw [v2]
    refine congrArg (keyF C.D) (funext fun x ↦ ?_)
    exact congrArg (p x + ·) (congrFun (MP12.simXFull_mulVec (helperMap C.D) (h1Of m)
      (keyPK (helperMap C.D) m Fb) Rh z) x).symm

end AdvancedCryptography.ExpLUT.Red.Key.Trap
