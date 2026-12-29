import PE.ExpLUT.ReductionKeyTrapMul
import PE.ExpLUT.ReductionKeyTrapLayout

/-!
# The two gadget decompositions in the rejection try

The first multiplication and subtraction give the target of the gadget digits `z`. The second
product multiplies the assembled coordinates `(0,z)`. By gadget recomposition the first target
is exactly `gadZ z`, so the second decomposition gives the input of the simulated trapdoor.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Trap

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

open Samplers

variable {D : Dims} {C : Consts} {env : String → ℕ}
  {σ τ : Registers C.D}

def targetZ (D : Dims) {κ : ℕ} (m : MPKt D κ) (Fb : BP (Pos κ)) (p : PI D → Rg D) :
    ZI D → Rg D := gadDec (S := setting D) (keyTarget m - pubShort (helperMap D) m Fb p)

def residual (D : Dims) {κ : ℕ} (m : MPKt D κ) (Fb : BP (Pos κ)) (z : ZI D → Rg D) :
    ZI D → Rg D := gadDec (S := setting D) (pubZ (helperMap D) m Fb z - gadZ z)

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

theorem copyZStep {b : KB} {i : ℕ} (hi : i < 2 ^ C.D.b) (hb : b.len C.D C.κ = KC C.D) :
    Step C (copyZ C b) (bindVar env "i" i) σ
      (wrReg σ b (i * BC C.D + C.D.mb) C.D.K fun r ↦ σ .zk (i * C.D.K + r)) := by
  refine stepCopy (b0 := .zk) (bo := b) (m := C.D.K) (o0 := i * C.D.K)
    (oo := i * BC C.D + C.D.mb) (by intro; trap_sizes) (by intro; trap_idx)
    (le_blk hi) (by intro; trap_idx) ?_
  rw [hb]
  exact beta_le _ hi

def GadInv (σ : Registers D) (z : ZI D → Rg D) (i : ℕ) (τ : Registers D) : Prop :=
  Except .key2 σ τ ∧ Blocks D 0 z 0 i (τ .key2)

theorem gadCopyStep {z : ZI C.D → Rg C.D} (hz : σ .zk = zF C.D z)
    {i : ℕ} (hi : i < 2 ^ C.D.b) (h : GadInv σ z i τ) :
    ∃ υ, Step C (copyZ C .key2) (bindVar env "i" i) τ υ ∧ GadInv σ z (i + 1) υ := by
  obtain ⟨hu, hy⟩ := h
  refine stepWrite (copyZStep hi rfl) fun υ fu vu ↦ ?_
  refine ⟨fun b h ↦ (fu b h).trans (hu b h), hy.next hi ?_ ?_ ?_⟩
  · intro r hr
    have he : (i + 1) * BC C.D = i * BC C.D + C.D.mb + C.D.K := by
      rw [Nat.succ_mul, Nat.add_assoc]
    rw [vu, upd_out _ _ (by omega)]
  · intro w hw
    have := beta_le _ hi
    rw [vu, upd_lt (by omega), hy _ (by omega), ite_eq_right (by omega)]
    rfl
  · intro c hc
    rw [vu, upd_mid hc, hu .zk (by decide), hz, KGC2.zF_eq C.D z hi hc]

theorem gadCopy {z : ZI C.D → Rg C.D} (hz : σ .zk = zF C.D z)
    (h0 : ZeroAt C.D (σ .key2) (KC C.D)) :
    Step C (.loop "i" (oc C "W") (copyZ C .key2)) env σ
      (Function.update σ .key2 (keyF C.D (assemble 0 z))) := by
  obtain ⟨τ, h, hτ, v⟩ := loopW (C := C) (env := env) (body := copyZ C .key2)
    (I := GadInv σ z) ⟨fun _ _ ↦ rfl, Blocks.zero h0⟩ (fun _ hi _ h ↦ gadCopyStep hz hi h)
  refine h.congr ?_
  intro b r hr
  by_cases hb : b = .key2
  · subst hb
    rw [Function.update_self]
    refine v.done (g := τ .key2) (fun _ _ ↦ rfl) ?_ r hr
    intro q
    have hpos := pPos_lt C.D (.inr q)
    rw [pPos, ← nLp_add, Nat.add_lt_add_iff_left] at hpos
    rw [v _ (by rw [← tail_add]; exact Nat.add_lt_add_left hpos _),
      ite_eq_right (show ¬ Key.kE C.D + tailPos C.D q < Key.kE C.D by omega)]
    rfl
  · rw [Function.update_of_ne hb, hτ _ hb]

theorem target_read {κ : ℕ} {m : MPKt D κ} {mp tg : ℕ → Rg D}
    (hm : ListAt D mp (mpkList m)) (ht : ZeroAt D tg (2 ^ D.b))
    (i : Fin (setting D).E.W) :
    upd tg 0 1 (fun r ↦ mp (EncRun.od D κ + r)) i = keyTarget m i := by
  by_cases hi : i = (setting D).row0
  · subst i
    have hd : mp (EncRun.od D κ) = m.d 0 := by
      have hx := hm (EncRun.od D κ) (by rw [length_mpkList, nMPK_eq, EncRun.P]; omega)
      have hn : nMPK D κ - 2 = EncRun.od D κ := by rw [nMPK_eq, EncRun.P]; omega
      have e := KGC1.mpkF_d D m
      rw [hn] at e
      exact hx.trans e
    change upd tg 0 1 _ 0 = _
    rw [upd0 (by decide), Nat.add_zero, hd, keyTarget, ite_eq_left rfl]
  · have hn : i.val ≠ 0 := fun e ↦ hi (Fin.ext e)
    rw [upd_ge (by omega), ht i i.isLt, keyTarget, ite_eq_right hi]

def decRegs : List KB := [.key2, .tg, .zk, .dz, .uu] ++ mulRegs

theorem Keeps.dec {σ τ : Registers D} (h : Keeps mulRegs σ τ) : Keeps decRegs σ τ :=
  fun b hb ↦ h b (fun e ↦ hb (List.mem_append_right _ e))

variable {m : MPKt C.D C.κ} {Fb : BP (Pos C.κ)} {p : PI C.D → Rg C.D}

def firstPart (C : Consts) : List Node := [
  product C .short,
  .copy (start .tg) (offset C .mpk (oc C "od")) (oc C "N"),
  sub C (oc C "W") (start .tg) (start .yk) (start .tg),
  digits C .tg .zk]

def secondPart (C : Consts) : List Node := [
  .loop "i" (oc C "W") (copyZ C .key2),
  product C .gad,
  sub C (oc C "W") (start .yk2) (start .tg) (start .dz),
  digits C .dz .uu]

def firstRegs : List KB := [.tg, .zk] ++ mulRegs

set_option maxHeartbeats 500000 in
theorem firstRun (hm : ListAt C.D (σ .mpk) (mpkList m))
    (hg : ∀ q < C2 C.D, σ .g0 q = Key.g0F C.D q)
    (ha : MatAtK C.D (σ .Acur) 0 (keyPK (helperMap C.D) m Fb))
    (hk : σ .key = keyF C.D (assemble p 0))
    (ht : ZeroAt C.D (σ .tg) (2 ^ C.D.b)) :
    ∃ τ, Runs C (firstPart C) env σ τ ∧ Keeps firstRegs σ τ ∧
      τ .zk = zF C.D (targetZ C.D m Fb p) ∧
      ∀ i : Fin (setting C.D).E.W, τ .tg i = gadZ (targetZ C.D m Fb p) i := by
  unfold firstPart
  refine runsStep (publicMap .short (p := p) (z := 0) hm hg ha hk) fun σ1 ⟨f1, v1⟩ ↦ ?_
  refine runsWrite (stepCopy (b0 := .mpk) (bo := .tg) (m := 1) (o0 := EncRun.od C.D C.κ)
    (oo := 0) (by intro; trap_sizes; rw [Nat.one_mul]) (by intro; trap_idx)
    (by change _ ≤ EncRun.od C.D C.κ + 2; omega) (by intro; trap_idx) Nat.one_le_two_pow)
    fun σ2 f2 v2 ↦ ?_
  have ht2 : ∀ i : Fin (setting C.D).E.W, σ2 .tg i = keyTarget m i := by
    rw [v2, f1 .mpk (by decide), f1 .tg (by decide)]
    exact target_read hm ht
  refine runsWrite (stepSub (b0 := .tg) (b1 := .yk) (bo := .tg) (m := 2 ^ C.D.b)
    (o0 := 0) (o1 := 0) (oo := 0) (by intro; trap_sizes) (by intro; trap_idx)
    (by rw [Nat.zero_add]; exact le_rfl) (by intro; trap_idx) (by rw [Nat.zero_add]; exact le_rfl)
    (by intro; trap_idx) (by rw [Nat.zero_add]; exact le_rfl)) fun σ3 f3 v3 ↦ ?_
  let y := keyTarget m - pubShort (helperMap C.D) m Fb p
  have ht3 : ∀ i : Fin (setting C.D).E.W, σ3 .tg i = y i := by
    intro i
    rw [v3, upd0 (show i.val < 2 ^ C.D.b from i.isLt), Nat.zero_add, ht2, f2 .yk (by decide)]
    exact congrArg (keyTarget m i - ·) (v1 i)
  refine runsWrite (digitsStep (b := .tg) (c := .zk) rfl rfl ht3) fun σ4 f4 v4 ↦ ?_
  have h1 : Keeps firstRegs σ σ1 := fun b hb ↦ f1 b (fun e ↦ hb (List.mem_append_right _ e))
  have h4 := ((h1.next f2 (by decide)).next f3 (by decide)).next f4 (by decide)
  refine runsEnd ⟨h4, v4, ?_⟩
  rw [f4 _ (by decide)]
  exact fun i ↦ (ht3 i).trans (congrFun (gadZ_gadDec (S := setting C.D) y) i).symm

set_option maxHeartbeats 500000 in
theorem secondRun {z : ZI C.D → Rg C.D} (hm : ListAt C.D (σ .mpk) (mpkList m))
    (hg : ∀ q < C2 C.D, σ .g0 q = Key.g0F C.D q)
    (ha : MatAtK C.D (σ .Acur) 0 (keyPK (helperMap C.D) m Fb))
    (h2 : ZeroAt C.D (σ .key2) (KC C.D)) (hz : σ .zk = zF C.D z)
    (ht : ∀ i : Fin (setting C.D).E.W, σ .tg i = gadZ z i) :
    ∃ τ, Runs C (secondPart C) env σ τ ∧ Keeps decRegs σ τ ∧
      τ .zk = zF C.D z ∧ τ .uu = zF C.D (residual C.D m Fb z) := by
  unfold secondPart
  refine runsWrite (gadCopy hz h2) fun σ5 f5 v5 ↦ ?_
  have h5 : Keeps decRegs σ σ5 := keepRefl.next f5 (by decide)
  refine runsStep (publicMap .gad (m := m) (Fb := Fb) (p := 0) (z := z)
    (by rw [h5 _ (by decide)]; exact hm) (by rw [h5 _ (by decide)]; exact hg)
    (by rw [h5 _ (by decide)]; exact ha) v5) fun σ6 ⟨f6, v6⟩ ↦ ?_
  have ht6 : ∀ i : Fin (setting C.D).E.W, σ6 .tg i = gadZ z i := by
    rw [f6 _ (by decide), f5 _ (by decide)]
    exact ht
  refine runsWrite (stepSub (b0 := .yk2) (b1 := .tg) (bo := .dz) (m := 2 ^ C.D.b)
    (o0 := 0) (o1 := 0) (oo := 0) (by intro; trap_sizes) (by intro; trap_idx)
    (by rw [Nat.zero_add]; exact le_rfl) (by intro; trap_idx) (by rw [Nat.zero_add]; exact le_rfl)
    (by intro; trap_idx) (by rw [Nat.zero_add]; exact le_rfl)) fun σ7 f7 v7 ↦ ?_
  have ht7 : ∀ i : Fin (setting C.D).E.W, σ7 .dz i = (pubZ (helperMap C.D) m Fb z - gadZ z) i := by
    intro i
    rw [v7, upd0 (show i.val < 2 ^ C.D.b from i.isLt), Nat.zero_add, ht6]
    exact congrArg (· - gadZ z i) (v6 i)
  refine runsWrite (digitsStep (b := .dz) (c := .uu) rfl rfl ht7) fun σ8 f8 v8 ↦ ?_
  refine runsEnd ⟨((h5.trans f6.dec).next f7 (by decide)).next f8 (by decide), ?_, v8⟩
  rw [f8 _ (by decide), f7 _ (by decide), f6 _ (by decide), f5 _ (by decide)]
  exact hz

theorem decomposeRun (hm : ListAt C.D (σ .mpk) (mpkList m))
    (hg : ∀ q < C2 C.D, σ .g0 q = Key.g0F C.D q)
    (ha : MatAtK C.D (σ .Acur) 0 (keyPK (helperMap C.D) m Fb))
    (hk : σ .key = keyF C.D (assemble p 0))
    (h2 : ZeroAt C.D (σ .key2) (KC C.D)) (ht : ZeroAt C.D (σ .tg) (2 ^ C.D.b)) :
    ∃ τ, Runs C (decompose C) env σ τ ∧ Keeps decRegs σ τ ∧
      τ .zk = zF C.D (targetZ C.D m Fb p) ∧
      τ .uu = zF C.D (residual C.D m Fb (targetZ C.D m Fb p)) := by
  obtain ⟨τ, e, u, hz, ht'⟩ := firstRun (env := env) hm hg ha hk ht
  obtain ⟨υ, e', u', hz', hu⟩ := secondRun (env := env) (m := m) (Fb := Fb)
    (by rw [u _ (by decide)]; exact hm) (by rw [u _ (by decide)]; exact hg)
    (by rw [u _ (by decide)]; exact ha) (by rw [u _ (by decide)]; exact h2) hz ht'
  refine ⟨υ, e.append e', ?_, hz', hu⟩
  refine Keeps.trans (τ := τ) ?_ u'
  intro b hb
  apply u b
  simp only [firstRegs, decRegs, List.mem_append, List.mem_cons, List.not_mem_nil] at hb ⊢
  tauto

end AdvancedCryptography.ExpLUT.Red.Key.Trap
