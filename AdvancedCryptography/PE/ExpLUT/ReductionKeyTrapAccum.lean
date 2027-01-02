import PE.ExpLUT.ReductionKeyTrapLayout
import PE.ExpLUT.ReductionKeyTrapRows

/-!
# Multiplication by the simulated trapdoor matrix

Each iteration overwrites the first half of a zero-padded column. The second half stays zero.
Thus the product reads just the first K columns of the selected block of V, as in `simX`.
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

variable {D : Dims} {C : Consts} {env : String → ℕ}
  {σ τ : Registers C.D}

/-- An entry among the first K columns of V, in dense short-coordinate order. -/
theorem read_V {v : ℕ → Rg D} {o : ℕ} {V : VMat (Wb D) (Jh D) (setting D)}
    (hv : VAt D v o V) (x : PI D) (c : Fin (setting D).τ) :
    v (o + (pPos D x * C2 D + c)) =
      pOf (S := setting D) (fun l ↦ V.1 l (0, c)) (fun r ↦ V.2 r (0, c)) x := by
  have he : colIdx (0, c) = c.val := by simp [colIdx]
  rcases x with ⟨i, w⟩ | ⟨i, j, r⟩ | r
  · have h := hv.1 (.inl (i, w)) (0, c)
    rw [he] at h
    exact h
  · have h := hv.1 (.inr (i, j, r)) (0, c)
    have hp : pPos D (.inr (.inl (i, j, r))) = lIdx D (.inr (i, j, r)) := by
      rw [pPos, tailPos, lIdx]
      ring
    rw [hp, ← he]
    exact h
  · have hp : pPos D (.inr (.inr r)) = nL D + colIdx r := by
      rw [pPos, tailPos, nL]
      ring
    rw [hp, ← he]
    exact hv.2 r (0, c)

/-- Contribution of one block to the shift. -/
def term (D : Dims) (v u : ℕ → Rg D) (i : ℕ) (x : PI D) : Rg D :=
  ∑ c ∈ Finset.range D.K, v (i * nV D + (pPos D x * C2 D + c)) * u (i * D.K + c)

def VBlocks (D : Dims) {κ : ℕ} (m : MPKt D κ) (Fb : BP (Pos κ))
    (Rh : SimMat (Wb D) (Jh D) (setting D)) (v : ℕ → Rg D) : Prop :=
  ∀ i < 2 ^ D.b, VAt D v (i * nV D)
    (vRounds (helperMap D) (h1Of m) (keyPK (helperMap D) m Fb) Rh (setting D).b le_rfl i)

theorem terms_eq {κ : ℕ} {m : MPKt D κ} {Fb : BP (Pos κ)}
    {Rh : SimMat (Wb D) (Jh D) (setting D)} {v : ℕ → Rg D} (hv : VBlocks D m Fb Rh v)
    (u : ZI D → Rg D) (x : PI D) :
    ∑ i ∈ Finset.range (2 ^ D.b), term D v (zF D u) i x =
      (simX (helperMap D) (h1Of m) (keyPK (helperMap D) m Fb) Rh *ᵥ u) x := by
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ term D v (zF D u) i x)]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [term, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [KGC2.zF_eq D u i.isLt c.isLt, read_V (hv _ i.isLt) x c]
  rfl

def UpperZero (D : Dims) (u : ℕ → Rg D) : Prop :=
  ∀ q, D.K ≤ q → q < C2 D → u q = 0

theorem UpperZero.copy {u : ℕ → Rg D} (hu : UpperZero D u) (f : ℕ → Rg D) :
    UpperZero D (upd u 0 D.K f) := by
  intro q hq h
  rw [upd_ge (by omega), hu q hq h]

theorem padded_dot (v u : ℕ → Rg D) (i : ℕ) (x : PI D) {up : ℕ → Rg D}
    (h : UpperZero D up) :
    dot (C2 D) (fun c ↦ v (i * nV D + (pPos D x * C2 D + c)))
      (upd up 0 D.K fun r ↦ u (i * D.K + r)) 0 = term D v u i x := by
  rw [dot, show C2 D = D.K + D.K from two_mul _, Finset.sum_range_add]
  refine (congrArg₂ (· + ·) ?_ (show _ = (0 : Rg D) from ?_)).trans (add_zero _)
  · exact Finset.sum_congr rfl fun c hc ↦ by
      rw [Nat.zero_add, upd_all _ _ _ (Finset.mem_range.mp hc), ← two_mul D.K]
  · refine Finset.sum_eq_zero fun c hc ↦ ?_
    have hc' := Finset.mem_range.mp hc
    rw [Nat.zero_add, upd_ge (by omega), h _ (by omega) (by unfold C2; omega), mul_zero]

def accRegs : List KB := [.up, .tT, .Tx]

def AccInv (σ : Registers D) (i : ℕ) (τ : Registers D) : Prop :=
  Keeps accRegs σ τ ∧ UpperZero D (τ .up) ∧
  ∀ x : PI D, τ .Tx (pPos D x) = ∑ j ∈ Finset.range i, term D (σ .Vr) (σ .zk) j x

theorem accStep {i : ℕ} (hi : i < 2 ^ C.D.b) (h : AccInv σ i τ) :
    ∃ υ, Step C (.seq (accumulate C)) (bindVar env "i" i) τ υ ∧ AccInv σ (i + 1) υ := by
  obtain ⟨hu, h0, ht⟩ := h
  refine stepSeq ?_
  unfold accumulate
  refine runsWrite (stepCopy (b0 := .zk) (bo := .up) (m := C.D.K) (o0 := i * C.D.K) (oo := 0)
    (by intro; trap_sizes) (by intro; trap_idx) (mul_add_le_mul hi) (by intro; trap_idx)
    (by change _ ≤ 2 * C.D.K; omega)) fun σ1 f1 v1 ↦ ?_
  refine runsWrite (stepMM (b0 := .Vr) (b1 := .up) (bo := .tT) (l := nLp C.D)
    (m := C2 C.D) (o0 := i * nV C.D) (o1 := 0) (oo := 0) (by intro; trap_sizes)
    (by intro; trap_idx) (mul_add_le_mul hi) (by intro; trap_idx) (by rw [Nat.zero_add]; exact le_rfl)
    (by intro; trap_idx) (by rw [Nat.zero_add]; exact le_rfl)) fun σ2 f2 v2 ↦ ?_
  refine runsWrite (stepAdd (b0 := .Tx) (b1 := .tT) (bo := .Tx) (m := nLp C.D)
    (o0 := 0) (o1 := 0) (oo := 0) (by intro; trap_sizes)
    (by intro; trap_idx) (by rw [Nat.zero_add]; exact le_rfl)
    (by intro; trap_idx) (by rw [Nat.zero_add]; exact le_rfl)
    (by intro; trap_idx) (by rw [Nat.zero_add]; exact le_rfl)) fun σ3 f3 v3 ↦ ?_
  refine runsEnd ⟨((hu.next f1 (by decide)).next f2 (by decide)).next f3 (by decide), ?_, ?_⟩
  · rw [f3 _ (by decide), f2 _ (by decide), v1]
    exact h0.copy _
  · intro x
    have hx := pPos_lt C.D x
    rw [v3, upd_all _ _ _ hx, Nat.zero_add, f2 .Tx (by decide), f1 .Tx (by decide), ht,
      Finset.sum_range_succ, v2, upd_all _ _ _ hx, v1, f1 .Vr (by decide), hu .Vr (by decide),
      hu .zk (by decide), padded_dot _ _ _ _ h0]

theorem accRun {m : MPKt C.D C.κ} {Fb : BP (Pos C.κ)}
    {Rh : SimMat (Wb C.D) (Jh C.D) (setting C.D)} {u : ZI C.D → Rg C.D}
    (hv : VBlocks C.D m Fb Rh (σ .Vr)) (hu : σ .zk = zF C.D u)
    (ht : ZeroAt C.D (σ .Tx) (nLp C.D)) (h0 : ZeroAt C.D (σ .up) (C2 C.D)) :
    ∃ τ, Step C (.loop "i" (oc C "W") (.seq (accumulate C))) env σ τ ∧
      Keeps accRegs σ τ ∧ ∀ x : PI C.D, τ .Tx (pPos C.D x) =
        (simX (helperMap C.D) (h1Of m) (keyPK (helperMap C.D) m Fb) Rh *ᵥ u) x := by
  have hz : AccInv σ 0 σ := by
    refine ⟨keepRefl, fun q _ h ↦ h0 q h, fun x ↦ ?_⟩
    rw [ht _ (pPos_lt C.D x), Finset.sum_range_zero]
  obtain ⟨τ, e, f, _, v⟩ := loopW (C := C) (env := env) (body := .seq (accumulate C))
    (I := AccInv σ) hz (fun _ hi _ h ↦ accStep hi h)
  refine ⟨τ, e, f, fun x ↦ ?_⟩
  rw [v, hu, terms_eq hv]

end AdvancedCryptography.ExpLUT.Red.Key.Trap
