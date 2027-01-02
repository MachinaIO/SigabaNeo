import SigabaNeoStd.Circuit.Run.Update
import SigabaNeoStd.Encode.ListBlocks
import PE.ExpLUT.ReductionOracleSizes

/-!
# The key channel: the run of a predicate on the attribute

The head of the own algorithm `key` parses the query word as the table word of a program
(`TableParse`) and runs the tables on the attribute bytes (`BPRun`). For the table word of a
program `F` at `κ ≥ 1`, the parse succeeds and the output bit of the run is the output of `F` on the
attribute (`bp_run_word`): with `b = ⌈log₂ (256 S)⌉`, the address `z + S x` of a state `z < S` and a
byte `x < 256` is below `2^b`, so each step of `bpStates` is a step of the program.
-/

set_option linter.unusedSectionVars false

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo.Circuit.Run
open SigabaNeo.Encode
open AdvancedCryptography.PE.BranchingProgram Arch

section Run

variable {S : ℕ} (hS : 0 < S)

/-- The tables `TableParse` outputs for a program `F` with `t + 1` layers. -/
def tabOf (b t : ℕ) (F : LayeredProgram (Symbol w8) S t) : List ℕ :=
  (List.range (t + 1)).flatMap fun i =>
    (List.range (2 ^ b)).map fun u => Growing.tableEntry hS F i u % 2 ^ b

theorem tableParse_word (b t : ℕ) (F : LayeredProgram (Symbol w8) S t) :
    tableParse S b (t + 1) (Growing.layerTableWord hS F) =
      [[1], tabOf hS b t F, (List.range (t + 1)).map fun i => if i = t then 1 else 0] := by
  unfold tableParse
  simp only [hS, dite_true]
  rw [Growing.decodeLayerTable_encode]
  simp [tabOf]

/-- One step of the program on the bytes `x`, the identity after the transitions. -/
def preStep (t : ℕ) (F : LayeredProgram (Symbol w8) S t) (x : Fin (t + 1) → Symbol w8)
    (i : ℕ) (z : Fin S) : Fin S :=
  if h : i < t then F.step ⟨i, h⟩ z (x ⟨i, by omega⟩) else z

theorem run_eq_iterN (t : ℕ) (F : LayeredProgram (Symbol w8) S t) (x : Fin (t + 1) → Symbol w8) :
    F.run ⟨0, hS⟩ (fun i => x i.castSucc) = iterN (preStep t F x) ⟨0, hS⟩ t := by
  rw [← foldl_iterN]
  unfold LayeredProgram.run
  congr 1
  funext z i
  simp only [preStep, dif_pos i.isLt]
  rfl

/-- The states of `BPRun` on the bytes of the attribute. -/
abbrev bpS (b t : ℕ) (F : LayeredProgram (Symbol w8) S t) (x : Fin (t + 1) → Symbol w8) (i : ℕ) :
    ℕ :=
  bpStates S b (tabOf hS b t F) ((List.ofFn x).map Fin.val) i

theorem bp_step (b t : ℕ) (hb : S * 256 ≤ 2 ^ b) (F : LayeredProgram (Symbol w8) S t)
    (x : Fin (t + 1) → Symbol w8) (i : ℕ) (hi : i < t + 1)
    (h : bpS hS b t F x i = (iterN (preStep t F x) ⟨0, hS⟩ i).val) :
    bpS hS b t F x (i + 1) =
      Growing.tableEntry hS F i (Growing.tableIndex (iterN (preStep t F x) ⟨0, hS⟩ i)
        (x ⟨i, hi⟩)) % 2 ^ b := by
  have hxi : ((List.ofFn x).map Fin.val).getD i 0 = (x ⟨i, hi⟩).val := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_ofFn]
  have hu : Growing.tableIndex (iterN (preStep t F x) ⟨0, hS⟩ i) (x ⟨i, hi⟩) < 2 ^ b := by
    have h1 := (iterN (preStep t F x) ⟨0, hS⟩ i).isLt
    have h3 : (x ⟨i, hi⟩).val < 256 := (x ⟨i, hi⟩).isLt
    unfold Growing.tableIndex
    nlinarith
  unfold bpS at h ⊢
  simp only [bpStates, h, hxi]
  rw [show (iterN (preStep t F x) ⟨0, hS⟩ i).val + S * (x ⟨i, hi⟩).val =
      Growing.tableIndex (iterN (preStep t F x) ⟨0, hS⟩ i) (x ⟨i, hi⟩) by
    unfold Growing.tableIndex; ring, Nat.mod_eq_of_lt hu]
  unfold tabOf
  rw [getD_flatMap_uniform _ (n := 2 ^ b) (by simp) 0 (by simpa using hi) hu]
  simp [List.getD_eq_getElem?_getD, hu]

theorem bpStates_eq (b t : ℕ) (hb : S * 256 ≤ 2 ^ b) (F : LayeredProgram (Symbol w8) S t)
    (x : Fin (t + 1) → Symbol w8) :
    ∀ i ≤ t, bpS hS b t F x i = (iterN (preStep t F x) ⟨0, hS⟩ i).val
  | 0, _ => rfl
  | i + 1, hi => by
    rw [bp_step hS b t hb F x i (by omega) (bpStates_eq b t hb F x i (by omega)),
      Growing.tableEntry_index, dif_pos (show i < t by omega)]
    simp only [iterN, preStep, dif_pos (show i < t by omega)]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Fin.isLt _) (by omega))

/-- **The output bit of the run** of the tables of `F` on the attribute `x` is the output of `F`. -/
theorem bp_out (b t : ℕ) (hb : S * 256 ≤ 2 ^ b) (F : LayeredProgram (Symbol w8) S t)
    (x : Fin (t + 1) → Symbol w8) :
    decide (bpS hS b t F x (t + 1) ≠ 0) = Growing.output hS (t + 1) F x := by
  rw [bp_step hS b t hb F x t (by omega) (bpStates_eq hS b t hb F x t le_rfl),
    Growing.tableEntry_index, dif_neg (lt_irrefl t)]
  have h2 : 2 ≤ 2 ^ b := by omega
  simp only [Growing.output, LayeredProgram.output, run_eq_iterN]
  have hx : x ⟨t, by omega⟩ = x (Fin.last t) := rfl
  rw [hx]
  cases F.out (iterN (preStep t F x) ⟨0, hS⟩ t) (x (Fin.last t))
  · simp
  · simp [Nat.mod_eq_of_lt (show 1 < 2 ^ b by omega)]

end Run

end AdvancedCryptography.ExpLUT.Red.Oracle
