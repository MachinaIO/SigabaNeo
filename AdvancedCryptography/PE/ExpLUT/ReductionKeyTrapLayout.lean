import PE.ExpLUT.ReductionKeyTrapMath
import PE.ExpLUT.ReductionOracleSelMidIdx2

/-!
# Coordinates of the dense proposal and of the assembled key

The proposal and the accumulated shift share an order of short coordinates. The key also
includes the gadget digits at the end of each first block. The indexing lemmas cover the whole
tail, including the special last columns, without assumptions on the sizes of the helper sets.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Trap

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

open Samplers

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

variable (D : Dims)

/-- The helper coordinates and the last columns. -/
abbrev Tail := (Fin (setting D).E.W × Jh D × Col (setting D).τ) ⊕ Col (setting D).τ

def tailPos : Tail D → ℕ
  | .inl (i, k, c) => i * (J2 D * C2 D) + jI D k * C2 D + cIdx c
  | .inr c => 2 ^ D.b * (J2 D * C2 D) + cIdx c

def pPos : PI D → ℕ
  | .inl (i, w) => i * D.mb + w
  | .inr q => 2 ^ D.b * D.mb + tailPos D q

theorem piL_parts : piL D =
    (prodL (fins (setting D).E.W) (fins D.mb)).map Sum.inl ++
      ((prodL (fins (setting D).E.W) (hcoords D)).map (fun p ↦ Sum.inr (Sum.inl p)) ++
      (cols (setting D).τ).map (fun c ↦ Sum.inr (Sum.inr c))) := by
  rw [piL, List.append_assoc]
  rfl

theorem length_piL : (piL D).length = nLp D := by
  rw [piL_parts, List.length_append, List.length_append, List.length_map, List.length_map,
    List.length_map, sm_length_prodL, sm_length_prodL, List.length_finRange, List.length_finRange,
    length_hcoords, length_cols', setting_W, nLp, nL]
  ring

theorem idx_piL (x : PI D) :
    @List.idxOf _ instBEqOfDecidableEq x (piL D) = pPos D x := by
  refine (idxOf_inst (piL D) x).trans ?_
  rw [piL_parts]
  cases x with
  | inl x =>
    rcases x with ⟨i, w⟩
    have hm : (Sum.inl (i, w) : PI D) ∈
        (prodL (fins (setting D).E.W) (fins D.mb)).map Sum.inl :=
      List.mem_map_of_mem (mem_prodL (List.mem_finRange _) (List.mem_finRange _))
    rw [idxOf_append_left hm, idxOf_map_eq Sum.inl_injective rfl,
      idxOf_prodL (List.mem_finRange _) (List.mem_finRange _), idxOf_fins, idxOf_fins,
      List.length_finRange]
    rfl
  | inr x =>
    have hm : (Sum.inr x : PI D) ∉
        (prodL (fins (setting D).E.W) (fins D.mb)).map Sum.inl :=
      notMem_map_of fun _ e ↦ Sum.inl_ne_inr e
    rw [idxOf_append_right hm, List.length_map, sm_length_prodL, List.length_finRange,
      List.length_finRange, pPos]
    refine congrArg (fun n ↦ 2 ^ D.b * D.mb + n) ?_
    cases x with
    | inl x =>
      rcases x with ⟨i, k, c⟩
      have hh : (Sum.inr (Sum.inl (i, k, c)) : PI D) ∈
          (prodL (fins (setting D).E.W) (hcoords D)).map
            (fun p ↦ (Sum.inr (Sum.inl p) : PI D)) :=
        List.mem_map_of_mem (mem_prodL (List.mem_finRange _) (mem_hcoords D (k, c)))
      rw [idxOf_append_left hh]
      refine (idxOf_map_eq (f := fun p : Fin (setting D).E.W × Jh D × Col (setting D).τ ↦
        (Sum.inr (Sum.inl p) : PI D)) (a := (i, k, c))
        (fun _ _ h ↦ Sum.inl_injective (Sum.inr_injective h)) rfl).trans ?_
      rw [idxOf_prodL (List.mem_finRange i) (mem_hcoords D (k, c)), idxOf_fins, length_hcoords]
      have h := idxOf_hcoords D k c
      erw [h]
      rw [← Nat.add_assoc]
      rfl
    | inr c =>
      have hh : (Sum.inr (Sum.inr c) : PI D) ∉
          (prodL (fins (setting D).E.W) (hcoords D)).map
            (fun p ↦ (Sum.inr (Sum.inl p) : PI D)) :=
        notMem_map_of fun _ e ↦ Sum.inl_ne_inr (Sum.inr_injective e)
      rw [idxOf_append_right hh, List.length_map, sm_length_prodL, List.length_finRange,
        length_hcoords, tailPos]
      refine congrArg _ ((idxOf_map_eq (f := fun c : Col (setting D).τ ↦
        (Sum.inr (Sum.inr c) : PI D)) (a := c)
        (fun _ _ h ↦ Sum.inr_injective (Sum.inr_injective h)) rfl).trans (idxOf_cols D c))

theorem pPos_lt (x : PI D) : pPos D x < nLp D := by
  rw [← length_piL, ← idx_piL, ← enumEquivD_val _ (enum_piL D)]
  exact Fin.isLt _

theorem tailPos_surj {r : ℕ} (hr : r < tailLen D) : ∃ q, tailPos D q = r := by
  have h : 2 ^ D.b * D.mb + r < (piL D).length := by
    rw [length_piL, ← nLp_add]
    omega
  obtain ⟨x, hx⟩ := (enumEquivD (piL D) (enum_piL D)).surjective ⟨_, h⟩
  have he := congrArg Fin.val hx
  rw [enumEquivD_val, idx_piL] at he
  rcases x with ⟨i, w⟩ | q
  · have hlt := lt_blk (show i.val < 2 ^ D.b from i.isLt) w.isLt
    simp only [pPos] at he
    omega
  · exact ⟨q, Nat.add_left_cancel he⟩

theorem key_tail (p : PI D → Rg D) (z : ZI D → Rg D) (q : Tail D) :
    keyF D (assemble p z) (Key.kE D + tailPos D q) = p (.inr q) := by
  rcases q with ⟨i, j, c⟩ | c
  · rw [tailPos, ← Nat.add_assoc, ← Nat.add_assoc]
    exact getD_keyList_E _ i j c
  · rw [tailPos, ← Nat.add_assoc]
    exact getD_keyList_L _ c

/-- All short and gadget entries of each completed block have their target values. -/
def Blocks (p : PI D → Rg D) (z : ZI D → Rg D) (init : ℕ → Rg D)
    (i : ℕ) (f : ℕ → Rg D) : Prop :=
  ∀ r < KC D, f r = if r < i * BC D then keyF D (assemble p z) r else init r

variable {D} {p : PI D → Rg D} {z : ZI D → Rg D} {f g init : ℕ → Rg D} {i : ℕ}

theorem Blocks.zero (h : ∀ r < KC D, f r = init r) : Blocks D p z init 0 f := by
  intro r hr
  simp only [h _ hr, Nat.zero_mul, Nat.not_lt_zero, ite_false]

theorem Blocks.next (hi : i < 2 ^ D.b) (h : Blocks D p z init i f)
    (hout : ∀ r, r < i * BC D ∨ (i + 1) * BC D ≤ r → g r = f r)
    (hs : ∀ w (hw : w < D.mb), g (i * BC D + w) = p (.inl (⟨i, hi⟩, ⟨w, hw⟩)))
    (hz : ∀ c (hc : c < D.K), g (i * BC D + D.mb + c) = z (⟨i, hi⟩, ⟨c, hc⟩)) :
    Blocks D p z init (i + 1) g := by
  intro r hr
  have hb : (i + 1) * BC D = i * BC D + D.mb + D.K := by
    rw [Nat.succ_mul, Nat.add_assoc]
  by_cases lo : r < i * BC D
  · rw [hout r (.inl lo), h r hr, ite_eq_left lo, ite_eq_left (by omega)]
  by_cases high : (i + 1) * BC D ≤ r
  · rw [hout r (.inr high), h r hr, ite_eq_right lo, ite_eq_right (by omega)]
  rw [ite_eq_left (by omega)]
  by_cases hb' : r < i * BC D + D.mb
  · obtain ⟨w, hw, rfl⟩ : ∃ w < D.mb, r = i * BC D + w :=
      ⟨r - i * BC D, by omega, by omega⟩
    exact (hs w hw).trans (KGC2.keyF_short D (assemble p z) hi hw).symm
  · obtain ⟨c, hc, rfl⟩ : ∃ c < D.K, r = i * BC D + D.mb + c :=
      ⟨r - (i * BC D + D.mb), by omega, by omega⟩
    exact (hz c hc).trans (KGC2.keyF_gad D (assemble p z) hi hc).symm

theorem Blocks.done (h : Blocks D p z init (2 ^ D.b) f)
    (hkeep : ∀ r < Key.kE D, g r = f r)
    (htail : ∀ q, g (Key.kE D + tailPos D q) = p (.inr q)) :
    ∀ r < KC D, g r = keyF D (assemble p z) r := by
  intro r hr
  by_cases ha : r < Key.kE D
  · rw [hkeep _ ha, h r hr, ite_eq_left ha]
  obtain ⟨q, hq⟩ := tailPos_surj D (r := r - Key.kE D) (by rw [← tail_add] at hr; omega)
  have he : r = Key.kE D + tailPos D q := by omega
  rw [he, htail, key_tail]

end AdvancedCryptography.ExpLUT.Red.Key.Trap
