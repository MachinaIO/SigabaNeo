import PE.ExpLUT.ReductionKeyTrapMath

/-!
# The row loop of the two public products

For each row, the circuit first dots the rotated public row with the entire key block. Each
iteration of the inner loop adds one rotated helper dot product to the same entry.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Trap

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

variable {D : Dims} {C : Consts} {env : String → ℕ}
  {σ τ : Registers C.D} {n : Node} {ns : List Node} {P Q : Registers C.D → Prop}

def Except (b : KB) (σ τ : Registers D) : Prop := ∀ c, c ≠ b → τ c = σ c

theorem keepRefl {ws : List KB} {σ : Registers D} : Keeps ws σ σ := fun _ _ ↦ rfl

theorem Keeps.next {ws : List KB} {σ τ υ : Registers D} {b : KB} (h : Keeps ws σ τ)
    (w : Except b τ υ) (hb : b ∈ ws) : Keeps ws σ υ := by
  intro c hc
  rw [w c (fun e ↦ hc (e ▸ hb)), h c hc]

theorem Keeps.trans {ws : List KB} {σ τ υ : Registers D} (h : Keeps ws σ τ)
    (g : Keeps ws τ υ) : Keeps ws σ υ := fun b hb ↦ (g b hb).trans (h b hb)

/-- Bind a write, abstracting the updated function before the next step. -/
theorem runsWrite {b : KB} {f : ℕ → Rg C.D}
    (h : Step C n env σ (Function.update σ b f))
    (k : ∀ τ, Except b σ τ → τ b = f → ∃ υ, Runs C ns env τ υ ∧ P υ) :
    ∃ υ, Runs C (n :: ns) env σ υ ∧ P υ := by
  obtain ⟨υ, h', hp⟩ := k _ (fun _ hcb ↦ Function.update_of_ne hcb _ _) (Function.update_self ..)
  exact ⟨υ, h.cons h', hp⟩

theorem runsStep (h : ∃ τ, Step C n env σ τ ∧ Q τ)
    (k : ∀ τ, Q τ → ∃ υ, Runs C ns env τ υ ∧ P υ) :
    ∃ υ, Runs C (n :: ns) env σ υ ∧ P υ := by
  obtain ⟨τ, e, q⟩ := h
  obtain ⟨υ, h', hp⟩ := k τ q
  exact ⟨υ, e.cons h', hp⟩

theorem stepSeq (h : ∃ τ, Runs C ns env σ τ ∧ P τ) :
    ∃ τ, Step C (.seq ns) env σ τ ∧ P τ := by
  obtain ⟨τ, e, q⟩ := h
  exact ⟨τ, e.seq, q⟩

theorem runsEnd (h : P σ) : ∃ τ, Runs C [] env σ τ ∧ P τ := ⟨σ, Runs.nil, h⟩

theorem loopW {body : Node} {I : ℕ → Registers C.D → Prop}
    (h0 : I 0 σ)
    (hstep : ∀ j < 2 ^ C.D.b, ∀ τ, I j τ →
      ∃ υ, Step C body (bindVar env "i" j) τ υ ∧ I (j + 1) υ) :
    ∃ τ, Step C (.loop "i" (oc C "W") body) env σ τ ∧ I (2 ^ C.D.b) τ :=
  stepLoop (sz := oc C "W") (fun _ ↦ oe_W C) I h0 hstep

def mulRegs : List KB := [.sB, .ck, .r1, .gk, .tg2, .yk, .yk2]

theorem dst_mem (d : Pass) : d.dst ∈ mulRegs := by cases d <;> decide

theorem src_not_mem (d : Pass) : d.src ∉ mulRegs := by cases d <;> decide

theorem src_len (d : Pass) : d.src.len D κ = KC D := by cases d <;> rfl

theorem dst_len (d : Pass) : d.dst.len D κ = 2 ^ D.b := by cases d <;> rfl

theorem Keeps.beta {σ τ : Registers D} (h : Keeps mulRegs σ τ) (d : Pass) (i : ℕ) :
    beta D d τ i = beta D d σ i := by
  unfold Trap.beta
  rw [h .mpk (by decide), h _ (src_not_mem d)]

theorem Keeps.eta {σ τ : Registers D} (h : Keeps mulRegs σ τ) (d : Pass) (i k : ℕ) :
    eta D d τ i k = eta D d σ i k := by
  unfold Trap.eta
  rw [h .mpk (by decide), h _ (src_not_mem d)]

theorem Keeps.gadget {σ τ : Registers D} (h : Keeps mulRegs σ τ) (d : Pass) (t neg i : ℕ) :
    gadget D d τ t neg i = gadget D d σ t neg i := by
  unfold Trap.gadget
  rw [h .g0 (by decide), h _ (src_not_mem d)]

def Rows (d : Pass) (σ : Registers D) (i : ℕ) (τ : Registers D) : Prop :=
  Keeps mulRegs σ τ ∧ ∀ j < i, τ d.dst j = row D d σ j (J2 D)

def Helpers (d : Pass) (σ : Registers D) (i k : ℕ) (τ : Registers D) : Prop :=
  Rows d σ i τ ∧ τ d.dst i = row D d σ i k

variable (d : Pass)

theorem helperStep {i k : ℕ} (hi : i < 2 ^ C.D.b) (hk : k < J2 C.D)
    (h : Helpers d σ i k τ) :
    ∃ υ, Step C (.seq (helperBody C d)) (bindVar (bindVar env "i" i) "k" k) τ υ ∧
      Helpers d σ i (k + 1) υ := by
  obtain ⟨⟨hu, hy⟩, hv⟩ := h
  refine stepSeq ?_
  unfold helperBody
  refine runsWrite (stepAut (b0 := .mpk) (bo := .ck) (j := i) (m := C2 C.D)
    (o0 := EncRun.oH C.D + k * M4 C.D) (by intro; trap_sizes; simp [bindVar])
    (by intro; trap_idx) (helper_le C.D hk) (by intro; trap_idx) rfl) fun σ1 f1 v1 ↦ ?_
  refine runsWrite (stepVM (b0 := .ck) (b1 := d.src) (bo := .r1) (o1 := hPos C.D i k)
    (m := C2 C.D) (oo := 0) (by intro; trap_sizes) (by intro; trap_idx) le_rfl
    (by intro; unfold hPos; trap_idx) (by rw [src_len]; exact hPos_le _ hi hk)
    (by intro; trap_idx) (by exact le_rfl)) fun σ2 f2 v2 ↦ ?_
  have hlen : i + 1 ≤ d.dst.len C.D C.κ := by rw [dst_len]; exact hi
  refine runsWrite (stepAdd (b0 := d.dst) (b1 := .r1) (bo := d.dst) (o0 := i) (o1 := 0)
    (oo := i) (m := 1) (by intro; trap_sizes) (by intro; trap_idx) hlen (by intro; trap_idx)
    le_rfl (by intro; trap_idx) hlen) fun σ3 f3 v3 ↦ ?_
  have e2 : σ2 d.dst = τ d.dst := by
    rw [f2 _ (by cases d <;> decide), f1 _ (by cases d <;> decide)]
  have r1 : σ2 .r1 0 = eta C.D d σ i k := by
    rw [v2, upd0 (by decide), v1, f1 _ (by cases d <;> decide), ← hu.eta d i k]
    rfl
  refine runsEnd ⟨⟨((hu.next f1 (by decide)).next f2 (by decide)).next f3 (dst_mem d),
    fun j hj ↦ ?_⟩, ?_⟩
  · rw [v3, upd_lt hj, e2, hy j hj]
  · rw [v3, upd_at le_rfl (by omega), Nat.sub_self, Nat.add_zero, Nat.zero_add, r1, e2, hv]
    unfold row
    rw [Finset.sum_range_succ, add_assoc]

theorem rowStep {i : ℕ} (hi : i < 2 ^ C.D.b) (h : Rows d σ i τ) :
    ∃ υ, Step C (.seq (rowBody C d)) (bindVar env "i" i) τ υ ∧ Rows d σ (i + 1) υ := by
  obtain ⟨hu, hy⟩ := h
  refine stepSeq ?_
  unfold rowBody
  refine runsWrite (stepAut (b0 := .mpk) (bo := .sB) (j := i) (m := BC C.D) (o0 := 0)
    (by intro; trap_sizes; simp [bindVar]) (by intro; trap_idx)
    (by rw [Nat.zero_add]; exact head_le _) (by intro; trap_idx) rfl) fun σ1 f1 v1 ↦ ?_
  have hb : i * BC C.D + BC C.D ≤ d.src.len C.D C.κ := by
    rw [src_len, ← tail_add]
    exact (le_blk hi).trans (Nat.le_add_right _ _)
  refine runsWrite (stepVM (b0 := .sB) (b1 := d.src) (bo := d.dst) (o1 := i * BC C.D)
    (m := BC C.D) (oo := i) (by intro; trap_sizes) (by intro; trap_idx) le_rfl
    (by intro; trap_idx) hb (by intro; trap_idx) (by rw [dst_len]; exact hi)) fun σ2 f2 v2 ↦ ?_
  have h0 : Helpers d σ i 0 σ2 := by
    refine ⟨⟨(hu.next f1 (by decide)).next f2 (dst_mem d), fun j hj ↦ ?_⟩, ?_⟩
    · rw [v2, upd_lt hj, f1 _ (by cases d <;> decide), hy j hj]
    · rw [v2, upd_at le_rfl (by omega), v1, f1 _ (by cases d <;> decide), row,
        Finset.sum_range_zero, add_zero, ← hu.beta d i]
      rfl
  refine runsStep (stepLoop (sz := oc C "J2") (fun _ ↦ oe_J2 C) (Helpers d σ i) h0
    (fun _ hk _ h ↦ helperStep d hi hk h)) fun σ3 ⟨⟨h3, y3⟩, v3⟩ ↦ ?_
  refine runsEnd ⟨h3, fun j hj ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · exact y3 j hj
  · exact v3

theorem rowsLoop :
    ∃ τ, Step C (.loop "i" (oc C "W") (.seq (rowBody C d))) env σ τ ∧
      Rows d σ (2 ^ C.D.b) τ :=
  loopW (I := Rows d σ) ⟨keepRefl, fun _ h ↦ by omega⟩ (fun _ hi _ h ↦ rowStep d hi h)

end AdvancedCryptography.ExpLUT.Red.Key.Trap
