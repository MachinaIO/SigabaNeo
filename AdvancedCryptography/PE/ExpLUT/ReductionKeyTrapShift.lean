import PE.ExpLUT.ReductionKeyTrapDec
import PE.ExpLUT.ReductionKeyTrapAccum

/-!
# Shifting the proposal

The first loop accumulates the shift in the dense layout. The next loop subtracts it from
the short coordinates of each block and inserts the gadget digits. A final subtraction covers
the contiguous tail.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Trap

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle


open Samplers Matrix

variable {D : Dims} {C : Consts} {env : String → ℕ} {σ τ : Registers C.D}
  {p t : PI C.D → Rg C.D} {z : ZI C.D → Rg C.D}

def ShiftInv (σ : Registers D) (p t : PI D → Rg D) (z : ZI D → Rg D) (i : ℕ)
    (τ : Registers D) : Prop :=
  Except .key σ τ ∧ Blocks D (p - t) z (keyF D (assemble p 0)) i (τ .key)

theorem shortKey {p t : PI D → Rg D} {i w : ℕ} (hi : i < 2 ^ D.b) (hw : w < D.mb) :
    keyF D (assemble p 0) (i * BC D + w) - t (.inl (⟨i, hi⟩, ⟨w, hw⟩)) =
      (p - t) (.inl (⟨i, hi⟩, ⟨w, hw⟩)) := by
  rw [KGC2.keyF_short D (assemble p 0) hi hw]
  rfl

theorem shiftStep (hz : σ .zk = zF C.D z) (ht : ∀ x, σ .Tx (pPos C.D x) = t x)
    {i : ℕ} (hi : i < 2 ^ C.D.b) (h : ShiftInv σ p t z i τ) :
    ∃ υ, Step C (.seq (shiftBody C)) (bindVar env "i" i) τ υ ∧ ShiftInv σ p t z (i + 1) υ := by
  obtain ⟨hu, hy⟩ := h
  have hk : i * BC C.D + C.D.mb ≤ KC C.D :=
    (Nat.le_add_right _ _).trans (beta_le _ hi)
  have hx : i * C.D.mb + C.D.mb ≤ nLp C.D := by
    rw [← nLp_add]
    exact (le_blk hi).trans (Nat.le_add_right _ _)
  refine stepSeq ?_
  unfold shiftBody
  refine runsWrite (stepSub (b0 := .key) (b1 := .Tx) (bo := .key) (m := C.D.mb)
    (o0 := i * BC C.D) (o1 := i * C.D.mb) (oo := i * BC C.D)
    (by intro; trap_sizes) (by intro; trap_idx) hk (by intro; trap_idx) hx
    (by intro; trap_idx) hk) fun σ1 f1 v1 ↦ ?_
  refine runsWrite (copyZStep hi rfl) fun σ2 f2 v2 ↦ ?_
  refine runsEnd ⟨fun b hb ↦ (f2 b hb).trans ((f1 b hb).trans (hu b hb)), hy.next hi ?_ ?_ ?_⟩
  · intro r hr
    have he : (i + 1) * BC C.D = i * BC C.D + C.D.mb + C.D.K := by
      rw [Nat.succ_mul, Nat.add_assoc]
    rw [v2, upd_out _ _ (by omega), v1, upd_out _ _ (by omega)]
  · intro w hw
    have he : σ .Tx (i * C.D.mb + w) = t (.inl (⟨i, hi⟩, ⟨w, hw⟩)) :=
      ht (.inl (⟨i, hi⟩, ⟨w, hw⟩))
    rw [v2, upd_lt (by omega), v1, upd_mid hw, hy _ (by omega), ite_eq_right (by omega),
      hu .Tx (by decide), he]
    exact shortKey hi hw
  · intro c hc
    rw [v2, upd_mid hc, f1 .zk (by decide), hu .zk (by decide), hz, KGC2.zF_eq C.D z hi hc]

theorem shiftTail (ht : ∀ x, σ .Tx (pPos C.D x) = t x)
    (h : ShiftInv σ p t z (2 ^ C.D.b) τ) :
    Step C (sub C (tailSize C) (offset C .key (oc C "kE"))
      (offset C .Tx (.mul (oc C "W") (oc C "mb"))) (offset C .key (oc C "kE"))) env τ
      (Function.update τ .key (keyF C.D (assemble (p - t) z))) := by
  obtain ⟨hu, hy⟩ := h
  refine Step.replace (stepSub (b0 := .key) (b1 := .Tx) (bo := .key) (m := tailLen C.D)
    (o0 := Key.kE C.D) (o1 := 2 ^ C.D.b * C.D.mb) (oo := Key.kE C.D)
    (by intro; trap_sizes) (by intro; trap_idx) (tail_add C.D).le (by intro; trap_idx)
    (nLp_add C.D).le (by intro; trap_idx) (tail_add C.D).le) ?_
  refine hy.done (fun _ hr ↦ upd_lt hr) ?_
  intro q
  have hpos := pPos_lt C.D (.inr q)
  rw [pPos, ← nLp_add, Nat.add_lt_add_iff_left] at hpos
  have he : σ .Tx (2 ^ C.D.b * C.D.mb + tailPos C.D q) = t (.inr q) := ht (.inr q)
  rw [upd_mid hpos, hy _ (by rw [← tail_add]; exact Nat.add_lt_add_left hpos _),
    ite_eq_right (show ¬ Key.kE C.D + tailPos C.D q < Key.kE C.D by omega),
    key_tail, hu .Tx (by decide), he]
  rfl

def shiftRegs : List KB := .key :: accRegs

theorem simTrap_apply {κ : ℕ} {m : MPKt D κ} {Fb : BP (Pos κ)}
    {Rh : SimMat (Wb D) (Jh D) (setting D)} {z : ZI D → Rg D} {f : ℕ → Rg D}
    (h : ∀ x : PI D, f (pPos D x) =
      (simX (helperMap D) (h1Of m) (keyPK (helperMap D) m Fb) Rh *ᵥ residual D m Fb z) x) :
    ∀ x : PI D, f (pPos D x) = simTrap (helperMap D) m Fb Rh z x := h

def shiftEnd (C : Consts) : List Node := [
  .loop "i" (oc C "W") (.seq (shiftBody C)),
  sub C (tailSize C) (offset C .key (oc C "kE"))
    (offset C .Tx (.mul (oc C "W") (oc C "mb"))) (offset C .key (oc C "kE"))]

theorem shiftEndRun (hk : σ .key = keyF C.D (assemble p 0)) (hz : σ .zk = zF C.D z)
    (ht : ∀ x, σ .Tx (pPos C.D x) = t x) :
    ∃ τ, Runs C (shiftEnd C) env σ τ ∧ Except .key σ τ ∧
      τ .key = keyF C.D (assemble (p - t) z) := by
  unfold shiftEnd
  have hi : ShiftInv σ p t z 0 σ :=
    ⟨fun _ _ ↦ rfl, Blocks.zero (fun r _ ↦ congrFun hk r)⟩
  refine runsStep (loopW (body := .seq (shiftBody C)) (I := ShiftInv σ p t z) hi
    (fun _ hi _ h ↦ shiftStep hz ht hi h)) fun σ2 h2 ↦ ?_
  refine runsWrite (shiftTail ht h2) fun σ3 f3 v3 ↦ ?_
  exact runsEnd ⟨fun b hb ↦ (f3 b hb).trans (h2.1 b hb), v3⟩

theorem shiftFromStep (hk : σ .key = keyF C.D (assemble p 0)) (hz : σ .zk = zF C.D z)
    (h : ∃ τ, Step C (.loop "i" (oc C "W") (.seq (accumulate C))) env σ τ ∧
      Keeps accRegs σ τ ∧ ∀ x, τ .Tx (pPos C.D x) = t x) :
    ∃ τ, Runs C (shift C) env σ τ ∧ Keeps shiftRegs σ τ ∧
      τ .key = keyF C.D (assemble (p - t) z) := by
  obtain ⟨σ1, e, f1, ht1⟩ := h
  have hz1 : σ1 .zk = zF C.D z := (f1 .zk (by decide)).trans hz
  have hk1 : σ1 .key = keyF C.D (assemble p 0) := (f1 .key (by decide)).trans hk
  obtain ⟨σ2, e', f2, v2⟩ := shiftEndRun (env := env) hk1 hz1 ht1
  refine ⟨σ2, e.cons e', ?_, v2⟩
  intro b hb
  simp only [shiftRegs, List.mem_cons, not_or] at hb
  rw [f2 b hb.1, f1 b hb.2]

theorem shiftRun {m : MPKt C.D C.κ} {Fb : BP (Pos C.κ)}
    {Rh : SimMat (Wb C.D) (Jh C.D) (setting C.D)}
    (hv : VBlocks C.D m Fb Rh (σ .Vr)) (hu : σ .uu = zF C.D (residual C.D m Fb z))
    (ht : ZeroAt C.D (σ .Tx) (nLp C.D)) (h0 : ZeroAt C.D (σ .up) (C2 C.D))
    (hk : σ .key = keyF C.D (assemble p 0)) (hz : σ .zk = zF C.D z) :
    ∃ τ, Runs C (shift C) env σ τ ∧ Keeps shiftRegs σ τ ∧
      τ .key = keyF C.D (assemble (p - simTrap (helperMap C.D) m Fb Rh z) z) := by
  refine shiftFromStep hk hz ?_
  obtain ⟨σ1, e, f1, v1⟩ := accRun (env := env) hv hu ht h0
  exact ⟨σ1, e, f1, simTrap_apply v1⟩

end AdvancedCryptography.ExpLUT.Red.Key.Trap
