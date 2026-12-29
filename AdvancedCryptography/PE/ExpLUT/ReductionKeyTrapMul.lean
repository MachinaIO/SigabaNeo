import PE.ExpLUT.ReductionKeyTrapRows

/-!
# The signed rotations and the final columns

The circuit runs the forward and inverse rotations for each basis index. The last dot product
contributes only at row zero. The result represents multiplication by `keyMat` for both passes.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Trap

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

open Samplers Matrix

variable {D : Dims} {C : Consts} {env : String → ℕ}
  {σ τ : Registers C.D} {P : Registers C.D → Prop}

theorem stepWrite {n : Node} {b : KB} {f : ℕ → Rg C.D}
    (h : Step C n env σ (Function.update σ b f))
    (k : ∀ τ, Except b σ τ → τ b = f → P τ) : ∃ τ, Step C n env σ τ ∧ P τ :=
  ⟨_, h, k _ (fun _ hcb ↦ Function.update_of_ne hcb _ _) (Function.update_self ..)⟩

def GadRows (d : Pass) (t neg : ℕ) (σ : Registers D) (i : ℕ) (τ : Registers D) : Prop :=
  Except .gk σ τ ∧ ∀ j < i, τ .gk j = gadget D d σ t neg j

def Rounds (d : Pass) (σ : Registers D) (t : ℕ) (τ : Registers D) : Prop :=
  Keeps mulRegs σ τ ∧ ∀ i < 2 ^ D.b, τ d.dst i = reduced D d σ t i

variable (d : Pass)

theorem gadStep {base : Size} {t neg i : ℕ}
    (hbase : ∀ k e, base.eval k e = Key.kE C.D + neg * C2 C.D) (hn : neg < 2)
    (ht : t < C.D.b) (hi : i < 2 ^ C.D.b) (h : GadRows d t neg σ i τ) :
    ∃ υ, Step C (gadProd C d base) (bindVar (bindVar env "t" t) "i" i) τ υ ∧
      GadRows d t neg σ (i + 1) υ := by
  obtain ⟨hu, hy⟩ := h
  unfold gadProd
  have hb : hPos C.D i (t * 2 + neg) + C2 C.D ≤ d.src.len C.D C.κ := by
    rw [src_len]
    exact hPos_le _ hi (by unfold J2; omega)
  refine stepWrite (stepMM (l := 1) (m := C2 C.D) (b0 := .g0) (b1 := d.src) (bo := .gk)
    (o0 := 0) (o1 := hPos C.D i (t * 2 + neg)) (oo := i)
    (by intro; trap_sizes) (by intro; trap_idx) (by rw [Nat.zero_add, Nat.one_mul]; exact le_rfl)
    ?_ hb (by intro; trap_idx) hi) fun σ1 f1 v1 ↦ ?_
  · intro kA
    simp (config := {decide := true}) only [Index.eval, oc, Size.eval, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, bindVar, ite_true, ite_false, hbase,
      oe_N, oe_C2, oe_J2, hPos]
    ring
  refine ⟨fun b h ↦ (f1 b h).trans (hu b h), fun j hj ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · rw [v1, upd_lt hj, hy j hj]
  · rw [v1, upd_at le_rfl (by omega), Nat.sub_self, hu .g0 (by decide),
      hu d.src (by cases d <;> decide)]
    simp only [Nat.zero_mul, Nat.zero_add, gadget]

theorem runGad {base : Size} {t neg : ℕ}
    (hbase : ∀ k e, base.eval k e = Key.kE C.D + neg * C2 C.D) (hn : neg < 2)
    (ht : t < C.D.b) (hu : Keeps mulRegs σ τ) :
    ∃ υ, Runs C (gadBody C d base neg) (bindVar env "t" t) τ υ ∧ Keeps mulRegs σ υ ∧
      ∀ i < 2 ^ C.D.b, υ d.dst i = τ d.dst i - rotation C.D d σ t neg i := by
  unfold gadBody
  refine runsStep (loopW (I := GadRows d t neg τ) ⟨fun _ _ ↦ rfl, fun _ h ↦ by omega⟩
    (fun _ hi _ h ↦ gadStep d hbase hn ht hi h)) fun σ1 ⟨f1, v1⟩ ↦ ?_
  refine runsWrite (stepRot (m := 2 ^ C.D.b) (b0 := .gk) (bo := .tg2) (t := 2 ^ t) (neg := neg)
    (by intro; trap_sizes; simp [bindVar]) (by intro; trap_idx) le_rfl
    (by intro; trap_idx) rfl) fun σ2 f2 v2 ↦ ?_
  have hb : 0 + 2 ^ C.D.b ≤ d.dst.len C.D C.κ := by rw [Nat.zero_add, dst_len]
  refine runsWrite (stepSub (m := 2 ^ C.D.b) (b0 := d.dst) (b1 := .tg2) (bo := d.dst)
    (o0 := 0) (o1 := 0) (oo := 0) (by intro; trap_sizes) (by intro; trap_idx) hb
    (by intro; trap_idx) (by rw [Nat.zero_add]; exact le_rfl)
    (by intro; trap_idx) hb) fun σ3 f3 v3 ↦ ?_
  refine runsEnd ⟨((hu.next f1 (by decide)).next f2 (by decide)).next f3 (dst_mem d),
    fun i hi ↦ ?_⟩
  rw [v3, upd0 hi, Nat.zero_add, f2 d.dst (by cases d <;> decide),
    f1 d.dst (by cases d <;> decide), v2]
  beta_reduce
  rw [v1 _ (Nat.mod_lt _ (Nat.two_pow_pos _)), hu.gadget, rotation]

theorem rotateStep {t : ℕ} (ht : t < C.D.b) (h : Rounds d σ t τ) :
    ∃ υ, Step C (.seq (rotateBody C d)) (bindVar env "t" t) τ υ ∧ Rounds d σ (t + 1) υ := by
  obtain ⟨hu, hy⟩ := h
  obtain ⟨σ1, r1, f1, v1⟩ := runGad (env := env) (base := oc C "kE") (neg := 0) d
    (by intros; simp only [Size.eval, oe_kE, Nat.zero_mul, Nat.add_zero]) (by decide) ht hu
  obtain ⟨σ2, r2, f2, v2⟩ := runGad (env := env) (base := .add (oc C "kE") (oc C "C2"))
    (neg := 1) d (by intros; simp only [Size.eval, oe_kE, oe_C2, Nat.one_mul]) (by decide)
    ht f1
  refine ⟨σ2, (r1.append r2).seq, f2, fun i hi ↦ ?_⟩
  rw [v2 i hi, v1 i hi, hy i hi, reduced, reduced, Finset.sum_range_succ]
  abel

theorem rotateLoop (h : Rows d σ (2 ^ C.D.b) τ) :
    ∃ υ, Step C (.loop "t" (oc C "b") (.seq (rotateBody C d))) env τ υ ∧
      Rounds d σ C.D.b υ := by
  refine stepLoop (sz := oc C "b") (fun _ ↦ oe_b C) (Rounds d σ)
    ⟨h.1, fun i hi ↦ ?_⟩ (fun _ ht _ h ↦ rotateStep d ht h)
  rw [reduced, Finset.sum_range_zero, sub_zero, h.2 i hi]

theorem productStep :
    ∃ τ, Step C (product C d) env σ τ ∧ Keeps mulRegs σ τ ∧
      ∀ i < 2 ^ C.D.b, τ d.dst i = computed C.D d σ i := by
  unfold product
  refine stepSeq ?_
  refine runsStep (rowsLoop d) fun σ1 h1 ↦ ?_
  refine runsStep (rotateLoop d h1) fun σ2 ⟨f2, v2⟩ ↦ ?_
  refine runsWrite (stepVM (b0 := .Acur) (b1 := d.src) (bo := .r1) (m := C2 C.D)
    (o1 := Key.kL C.D) (oo := 0) (by intro; trap_sizes) (by intro; trap_idx)
    (by change C2 C.D ≤ M4 C.D; unfold C2 M4; omega) (by intro; trap_idx)
    (by rw [src_len]) (by intro; trap_idx) le_rfl) fun σ3 f3 v3 ↦ ?_
  have hb : 0 + 1 ≤ d.dst.len C.D C.κ := by rw [dst_len]; exact Nat.one_le_two_pow
  refine runsWrite (stepAdd (b0 := d.dst) (b1 := .r1) (bo := d.dst) (m := 1)
    (o0 := 0) (o1 := 0) (oo := 0) (by intro; trap_sizes) (by intro; trap_idx) hb
    (by intro; trap_idx) le_rfl (by intro; trap_idx) hb) fun σ4 f4 v4 ↦ ?_
  refine runsEnd ⟨(f2.next f3 (by decide)).next f4 (dst_mem d), fun i hi ↦ ?_⟩
  rw [v4, computed]
  by_cases h0 : i = 0
  · subst i
    rw [upd0 (by decide), Nat.zero_add, f3 d.dst (by cases d <;> decide),
      v2 _ hi, v3, upd0 (by decide), f2 _ (by decide), f2 _ (src_not_mem d), ite_eq_left rfl]
  · rw [upd_ge (by omega), f3 d.dst (by cases d <;> decide), v2 _ hi, ite_eq_right h0, add_zero]

/-- Both uses of the public map, including the loop-rotated gadget terms. -/
theorem publicMap {m : MPKt C.D C.κ} {Fb : BP (Pos C.κ)}
    {p : PI C.D → Rg C.D} {z : ZI C.D → Rg C.D}
    (hm : ListAt C.D (σ .mpk) (mpkList m))
    (hg : ∀ q < C2 C.D, σ .g0 q = Key.g0F C.D q)
    (ha : MatAtK C.D (σ .Acur) 0 (keyPK (helperMap C.D) m Fb))
    (hk : σ d.src = keyF C.D (assemble p z)) :
    ∃ τ, Step C (product C d) env σ τ ∧ Keeps mulRegs σ τ ∧
      ∀ i : Fin (setting C.D).E.W, τ d.dst i = (keyMat (helperMap C.D) m Fb *ᵥ assemble p z) i := by
  obtain ⟨τ, h, f, v⟩ := productStep (env := env) (C := C) (σ := σ) d
  exact ⟨τ, h, f, fun i ↦ (v i i.isLt).trans (computed_eq hm hg ha hk i)⟩

end AdvancedCryptography.ExpLUT.Red.Key.Trap
