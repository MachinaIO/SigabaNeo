import PE.ExpLUT.ReductionKeyTrapMul

/-!
# The gadget digits of the remaining syndrome

The product and the subtraction give the syndrome that the perturbation leaves open. Its
gadget digits are the input of the trapdoor correction.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Trap

open SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

open Samplers Matrix

variable {D : Dims} {C : Consts} {env : String → ℕ}
  {σ τ : Registers C.D}

/-- The gadget digits of the syndrome left by the perturbation `p`. -/
def targetZ (D : Dims) {κ : ℕ} (m : MPKt D κ) (Fb : BP (Pos κ)) (p : Keyt D) : ZI D → Rg D :=
  decK D (keyTarget m - keyMat (helperMap D) m Fb *ᵥ p)

theorem digit_value {f : ℕ → Rg D} {y : Fin (setting D).E.W → Rg D}
    (h : ∀ i : Fin (setting D).E.W, f i = y i) {q : ℕ} (hq : q < 2 ^ D.b * D.K) :
    binaryDigit (f (q / D.K)) (q % D.K) = zF D (gadDec (S := setting D) y) q := by
  rw [zF, dite_eq_left hq]
  have hi := (Nat.div_lt_iff_lt_mul D.K_pos).mpr hq
  have he : f (q / D.K) = y ⟨_, hi⟩ := h ⟨_, hi⟩
  rw [he]
  rfl

theorem digitsStep {b c : KB} {y : Fin (setting C.D).E.W → Rg C.D}
    (hb : b.len C.D C.κ = 2 ^ C.D.b) (hc : c.len C.D C.κ = 2 ^ C.D.b * C.D.K)
    (h : ∀ i : Fin (setting C.D).E.W, σ b i = y i) :
    Step C (digits C b c) env σ (Function.update σ c (zF C.D (gadDec (S := setting C.D) y))) := by
  refine Step.replace (stepDigits (b0 := b) (bo := c) (m := 2 ^ C.D.b)
    (by intro; trap_sizes) (by intro; trap_idx) hb.ge (by intro; trap_idx) hc.symm) ?_
  intro q hq
  rw [hc] at hq
  exact digit_value h hq

theorem target_read {κ : ℕ} {m : MPKt D κ} {mp tg : ℕ → Rg D}
    (hm : ListAt D mp (mpkList m)) (ht : ZeroAt D tg (2 ^ D.b))
    (i : Fin (setting D).E.W) :
    upd tg 0 1 (fun r ↦ mp (Arch.od D κ + r)) i = keyTarget m i := by
  by_cases hi : i = (setting D).row0
  · subst i
    have hd : mp (Arch.od D κ) = m.d 0 := by
      have hx := hm (Arch.od D κ) (by rw [length_mpkList, nMPK_eq, EncRun.P]; omega)
      have hn : nMPK D κ - 2 = Arch.od D κ := by rw [nMPK_eq, EncRun.P]; omega
      have e := KGC1.mpkF_d D m
      rw [hn] at e
      exact hx.trans e
    change upd tg 0 1 _ 0 = _
    rw [upd_all _ _ _ (by decide), Nat.add_zero, hd, keyTarget, ite_eq_left rfl]
  · have hn : i.val ≠ 0 := fun e ↦ hi (Fin.ext e)
    rw [upd_ge (by omega), ht i i.isLt, keyTarget, ite_eq_right hi]

def decRegs : List KB := [.tg, .zk] ++ mulRegs

variable {m : MPKt C.D C.κ} {Fb : BP (Pos C.κ)} {p : Keyt C.D}

set_option maxHeartbeats 500000 in
theorem decomposeRun (hm : ListAt C.D (σ .mpk) (mpkList m))
    (hg : ∀ q < C2 C.D, σ .g0 q = Key.g0F C.D q)
    (ha : MatAtK C.D (σ .Acur) 0 (keyPK (helperMap C.D) m Fb))
    (hk : σ .key = keyF C.D p)
    (ht : ZeroAt C.D (σ .tg) (2 ^ C.D.b)) :
    ∃ τ, Runs C (decompose C) env σ τ ∧ Keeps decRegs σ τ ∧
      τ .zk = zF C.D (targetZ C.D m Fb p) := by
  unfold decompose
  refine runsStep (publicMap (k := p) hm hg ha hk) fun σ1 ⟨f1, v1⟩ ↦ ?_
  refine runsWrite (stepCopy (b0 := .mpk) (bo := .tg) (m := 1) (o0 := Arch.od C.D C.κ)
    (oo := 0) (by intro; trap_sizes; rw [Nat.one_mul]) (by intro; trap_idx)
    (by change _ ≤ Arch.od C.D C.κ + 2; omega) (by intro; trap_idx) Nat.one_le_two_pow)
    fun σ2 f2 v2 ↦ ?_
  have ht2 : ∀ i : Fin (setting C.D).E.W, σ2 .tg i = keyTarget m i := by
    rw [v2, f1 .mpk (by decide), f1 .tg (by decide)]
    exact target_read hm ht
  refine runsWrite (stepSub (b0 := .tg) (b1 := .yk) (bo := .tg) (m := 2 ^ C.D.b)
    (o0 := 0) (o1 := 0) (oo := 0) (by intro; trap_sizes) (by intro; trap_idx)
    (by rw [Nat.zero_add]; exact le_rfl) (by intro; trap_idx) (by rw [Nat.zero_add]; exact le_rfl)
    (by intro; trap_idx) (by rw [Nat.zero_add]; exact le_rfl)) fun σ3 f3 v3 ↦ ?_
  let y := keyTarget m - keyMat (helperMap C.D) m Fb *ᵥ p
  have ht3 : ∀ i : Fin (setting C.D).E.W, σ3 .tg i = y i := by
    intro i
    rw [v3, upd_all _ _ _ (show i.val < 2 ^ C.D.b from i.isLt), Nat.zero_add, ht2, f2 .yk (by decide)]
    exact congrArg (keyTarget m i - ·) (v1 i)
  refine runsWrite (digitsStep (b := .tg) (c := .zk) rfl rfl ht3) fun σ4 f4 v4 ↦ ?_
  have h1 : Keeps decRegs σ σ1 := fun b hb ↦ f1 b (fun e ↦ hb (List.mem_append_right _ e))
  exact runsEnd ⟨((h1.next f2 (by decide)).next f3 (by decide)).next f4 (by decide), v4⟩

end AdvancedCryptography.ExpLUT.Red.Key.Trap
