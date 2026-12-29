import PE.ExpLUT.ReductionKeyState
import PE.ExpLUT.RunDecWords
import PE.ExpLUT.RunDecAlg
import PE.ExpLUT.ReductionOracleSelMidDetC

/-!
# Layout facts for the key loops

The gadget columns and rows of a simulation matrix have bounded, injective indices.
The transposed gadget decomposition and the row product at these indices agree with the
corresponding matrices. Updating represented ring buffers preserves the buffer bounds.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Matrix
open Arch Dim Arch.EncRun Oracle

variable {D : Dims}

theorem cIdx_lt (c : Col D.K) : cIdx c < C2 D := Arch.colIdx_lt c

theorem cIdx_injective : Function.Injective (cIdx (τ := D.K)) :=
  Arch.colIdx_injective (D := D)

theorem jI_lt (k : Jh D) : jI D k < J2 D := Arch.jIdx_lt k

theorem lIdx_lt (l : LCol (Wb D) (Jh D) (setting D).τ (setting D).E.W) :
    lIdx D l < nL D := by
  rcases l with ⟨i, w⟩ | ⟨i, k, c⟩
  · exact (lt_blk (show i.val < 2 ^ D.b from i.isLt) w.isLt).trans_le (Nat.le_add_right _ _)
  · rw [lIdx, nL, Nat.add_assoc]
    exact Nat.add_lt_add_left
      (lt_blk (lt_blk (show i.val < 2 ^ D.b from i.isLt) (jI_lt k)) (cIdx_lt c)) _

/-- Uniqueness of a row and column from an offset within a row-major matrix. -/
theorem row_col_eq {i j n c d : ℕ} (hc : c < n) (hd : d < n)
    (h : i * n + c = j * n + d) : i = j ∧ c = d := by
  have he := congrArg (· % n) h
  rw [Nat.mul_add_mod_of_lt hc, Nat.mul_add_mod_of_lt hd] at he
  exact ⟨Nat.mul_right_cancel (by omega : 0 < n) (by omega), he⟩

theorem lIdx_injective : Function.Injective (lIdx D) := by
  rintro (⟨i, w⟩ | ⟨i, k, c⟩) (⟨i', w'⟩ | ⟨i', k', c'⟩) h
  · obtain ⟨hi, hw⟩ := row_col_eq w.isLt w'.isLt h
    rw [Fin.ext hi, Fin.ext hw]
  · have := lt_blk (show i.val < 2 ^ D.b from i.isLt) w.isLt
    simp only [lIdx] at h
    omega
  · have := lt_blk (show i'.val < 2 ^ D.b from i'.isLt) w'.isLt
    simp only [lIdx] at h
    omega
  · simp only [lIdx, Nat.add_assoc, Nat.add_right_inj] at h
    obtain ⟨hk, hc⟩ := row_col_eq (cIdx_lt c) (cIdx_lt c') h
    obtain ⟨hi, hk'⟩ := row_col_eq (jI_lt k) (jI_lt k') hk
    rw [Fin.ext hi, Arch.jIdx_injective (D := D) hk', cIdx_injective (D := D) hc]

theorem jη_eq (i : Fin (setting D).E.W) (k : Jh D)
    (l : LCol (Wb D) (Jh D) (setting D).τ (setting D).E.W) (c : Col (setting D).τ) :
    jη (S := setting D) i k l c =
      if lIdx D l = lIdx D (.inr (i, k, c)) then 1 else 0 := by
  simp only [(lIdx_injective (D := D)).eq_iff]
  rcases l with ⟨j, w⟩ | ⟨j, k', c'⟩
  · simp only [Sum.inl_ne_inr, ite_false]
    rfl
  · simp only [Sum.inr.injEq]
    change (if j = i ∧ k' = k ∧ c' = c then (1 : Rg D) else 0) = _
    simp only [Prod.mk.injEq]

theorem cIdx_div (u : ℕ) (c : Col D.K) : (u * C2 D + cIdx c) / C2 D = u := by
  have h := cIdx_lt c
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < C2 D), Nat.div_eq_of_lt h,
    Nat.zero_add]

theorem cIdx_mod (u : ℕ) (c : Col D.K) : (u * C2 D + cIdx c) % C2 D = cIdx c :=
  Nat.mul_add_mod_of_lt (cIdx_lt c)

theorem cIdx_modK (u : ℕ) (c : Col D.K) : (u * C2 D + cIdx c) % D.K = c.2 := by
  rw [← Nat.mod_mod_of_dvd _ (dvd_mul_left D.K 2), cIdx_mod]
  exact EncRun.colIdx_mod c

theorem ginvF_at {f : ℕ → Rg D} {M : Matrix (Fin 2) (Col D.K) (Rg D)}
    (hf : MatAtK D f 0 M) (c x : Col D.K) :
    ginvF D f (cIdx c * C2 D + cIdx x) = (setting D).ginv M x c := by
  have hx : cIdx x / D.K = x.1 := EncRun.colIdx_div x
  have hm := hf x.1 c
  rw [Nat.zero_add] at hm
  rw [ginvF, cIdx_modK, cIdx_div, cIdx_mod, hx]
  exact (congrArg (fun y ↦ binaryDigit y x.2) hm).trans
    (ginv_eq_binaryDigit D M x.1 x.2 c).symm

/-- A row product from the circuit's left matrix and its transposed right matrix. -/
theorem mm_row {ι : Type*} {M : Matrix ι (Col D.K) (Rg D)}
    {G : Matrix (Col D.K) (Col D.K) (Rg D)} {f g : ℕ → Rg D} {r : ι} {u : ℕ}
    (hf : ∀ x, f (u * C2 D + cIdx x) = M r x)
    (hg : ∀ c x, g (cIdx c * C2 D + cIdx x) = G x c) (c : Col D.K) :
    mmF D (C2 D) (C2 D) f g (u * C2 D + cIdx c) = (M * G) r c := by
  simp only [mmF, cIdx_div, cIdx_mod, Matrix.mul_apply]
  symm
  refine Arch.sum_col_eq_range (D := D) _ _ fun x ↦ ?_
  exact congrArg₂ (· * ·) (hf x) (hg c x)

variable {C : Consts} {F F' : String → List ℕ} {σ σ' : KB → ℕ → Rg C.D}

theorem krep_fits (hF : KFits C F) (h' : KRep C F' σ')
    (hu : ∀ x, (∀ b : KB, b.name ≠ x) → F' x = F x) : KFits C F' := by
  intro buf hbuf
  by_cases hx : ∃ b : KB, b.name = buf.name
  · obtain ⟨b, hb⟩ := hx
    rw [← hb, h' b, ownL_kb, ownW_kb, length_rlistE]
    exact ⟨rfl, rlist_D_lt C.D _⟩
  · rw [hu _ (fun b e ↦ hx ⟨b, e⟩)]
    exact hF buf hbuf

theorem krep_except {ws : List KB} (h : KRep C F σ) (h' : KRep C F' σ')
    (hu : ∀ x, (∀ b : KB, b.name ≠ x) → F' x = F x) (hk : ∀ b ∉ ws, σ' b = σ b) :
    ∀ x ∉ ws.map KB.name, F' x = F x := by
  intro x hx
  by_cases he : ∃ b : KB, b.name = x
  · obtain ⟨b, rfl⟩ := he
    rw [h b, h' b, hk b (fun hb ↦ hx (List.mem_map.mpr ⟨b, hb, rfl⟩))]
  · exact hu _ (fun b e ↦ he ⟨b, e⟩)

end AdvancedCryptography.ExpLUT.Red.Key
