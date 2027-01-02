import SigabaNeoStd.Encode.ListBlocks
import PE.ExpLUT.ReductionKeyState

/-!
# The predicate trace in the key channel

On a canonical table word every entry fits the lookup width. The buffered states and the
addresses of all the lookups thus agree with the scheme's branching program, including the
last lookup, whose output is a bit even for a program of width one.
-/

namespace AdvancedCryptography.ExpLUT.Red.Key

open SigabaNeo.Encode
open AdvancedCryptography.PE.BranchingProgram Arch Dim Oracle

variable {S t : ℕ} (hS : 0 < S) (F : LayeredProgram (Symbol w8) S t)
  (x : Growing.Attribute (t + 1))

theorem head_entry_lt (i : ℕ) (u : ℕ) :
    Growing.tableEntry hS F i u < Predicate.Wd S := by
  have hW := Predicate.S_mul_le_W S
  rcases Nat.lt_or_ge i t with hi | hi
  · exact lt_of_lt_of_le (Predicate.tableEntry_lt hS F hi u) (by omega)
  · rw [Predicate.tableEntry_ge hS F hi]
    rcases Predicate.tableEntry_out_le hS F u with h | h <;> omega

theorem head_tab_eq :
    tabOf hS (addr S) t F = tabL S (t + 1) (Predicate.bp hS F) := by
  refine List.flatMap_congr fun i _ ↦ List.map_congr_left fun u hu ↦ ?_
  change Growing.tableEntry hS F i u % Predicate.Wd S =
    Growing.tableEntry hS F i ((u % S + S * (u / S)) % Predicate.Wd S)
  rw [Nat.mod_eq_of_lt (head_entry_lt hS F i u), Nat.mod_add_div,
    Nat.mod_eq_of_lt (List.mem_range.mp hu)]

theorem head_mode_eq :
    ((List.range (t + 1)).map fun i ↦ if i = t then 1 else 0) = modeL (t + 1) := by
  refine List.map_congr_left fun i hi ↦ ?_
  have := List.mem_range.mp hi
  split_ifs <;> omega

theorem head_byte {i : ℕ} (hi : i < t + 1) :
    ((List.ofFn x).map Fin.val).getD i 0 = Predicate.attr x ((Predicate.bp hS F).read i) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_ofFn]
  have he : (Predicate.bp hS F).read i = ⟨i, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
  rw [he]
  rfl

theorem head_address_lt {i : ℕ} (hi : i < t + 1) :
    (Predicate.bp hS F).state (Predicate.attr x) i +
        S * Predicate.attr x ((Predicate.bp hS F).read i) < Predicate.Wd S := by
  have wf := Predicate.bp_wf hS F
  exact BP.add_lt_W _ wf _ _ (BP.state_lt _ wf _ (Predicate.attr_lt x) i hi)
    (Predicate.attr_lt x _)

/-- No reduction modulo the address width changes a state, a lookup index, or a table entry. -/
theorem head_state_eq :
    ∀ i ≤ t + 1, bpS hS (addr S) t F x i = (Predicate.bp hS F).state (Predicate.attr x) i
  | 0, _ => rfl
  | i + 1, hi => by
    have hi' : i < t + 1 := hi
    have ih := head_state_eq i (by omega)
    have hu := head_address_lt hS F x hi'
    unfold bpS at ih ⊢
    rw [bpStates, ih, head_byte hS F x hi', Nat.mod_eq_of_lt hu]
    unfold tabOf
    rw [getD_flatMap_uniform _ (n := 2 ^ addr S) (by simp) 0 (by simpa using hi') hu,
      List.getElem_range, List.getD_eq_getElem _ _ (by simpa using hu),
      List.getElem_map, List.getElem_range]
    rw [Nat.mod_eq_of_lt (head_entry_lt hS F _ _), Nat.mod_eq_of_lt (head_entry_lt hS F _ _)]
    change _ = Growing.tableEntry hS F i ((_ + S * _) % Predicate.Wd S)
    rw [Nat.mod_eq_of_lt hu]

theorem head_zst_eq :
    (List.range (t + 1 + 1)).map (bpS hS (addr S) t F x) =
      (List.range (t + 1 + 1)).map ((Predicate.bp hS F).state (Predicate.attr x)) :=
  List.map_congr_left fun i hi ↦ head_state_eq hS F x i (Nat.le_of_lt_succ (List.mem_range.mp hi))

theorem head_ust_eq :
    ((List.range (t + 1)).map fun i ↦
      (bpS hS (addr S) t F x i + S * ((List.ofFn x).map Fin.val).getD i 0) % 2 ^ addr S) =
    ((List.range (t + 1)).map fun i ↦
      (Predicate.bp hS F).state (Predicate.attr x) i +
        (Predicate.bp hS F).w * Predicate.attr x ((Predicate.bp hS F).read i)) := by
  refine List.map_congr_left fun i hi ↦ ?_
  have hi' := List.mem_range.mp hi
  rw [head_state_eq hS F x i hi'.le, head_byte hS F x hi',
    Nat.mod_eq_of_lt (head_address_lt hS F x hi')]
  rfl

end AdvancedCryptography.ExpLUT.Red.Key
