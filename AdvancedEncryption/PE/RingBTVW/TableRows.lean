import PE.GrowingBranchingProgram
import SigabaNeoStd.Lattices.ProgAlgo.MatAdd
import SigabaNeoStd.Machines.Prog.Dispatch

/-!
# The rows of a table word

The canonical word of a growing branching program (`Growing.tableWord`) is a list of rows: one
transition row of `rowWidth S` bits per layer, then the output row of `2^b` bits
(`layerTableWord_rows`). `decode` reads a program from any word row by row, blanks read as
`false` (`decode_tableWord`), and `tableBlocks` lists the rows as blocks of the word, re-encoding
each one (`blocksWord_tableBlocks`): a word is canonical exactly when it is the word of its
decoding (`canonical_iff`).
-/

namespace AdvancedEncryption.RingBTVW.TableRows

open SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog PE.BranchingProgram PE.BranchingProgram.Growing

variable {S : ℕ} (hS : 0 < S)

/-- The bits of a transition row. -/
def rowWidth (S : ℕ) : ℕ := 2 ^ tableAddress S * tableAddress S

/-- The state and byte of an address. -/
def addrState (u : ℕ) : Fin S := ⟨u % S, Nat.mod_lt _ hS⟩
def addrByte (S u : ℕ) : Symbol w8 := ⟨(u / S) % 2 ^ w8.bits, Nat.mod_lt _ (by decide)⟩

/-- The transition read from a row. -/
def rowStep (r : List Bool) (z : Fin S) (a : Symbol w8) : Fin S :=
  ⟨val ((r.drop (tableAddress S * tableIndex z a)).take (tableAddress S)) % S, Nat.mod_lt _ hS⟩

/-- The output read from a row. -/
def rowOut (r : List Bool) (z : Fin S) (a : Symbol w8) : Bool := r.getD (tableIndex z a) false

/-- The canonical row of a transition. -/
def rowWord (f : Fin S → Symbol w8 → Fin S) : List Bool :=
  concatN (2 ^ tableAddress S) fun u => toBits (tableAddress S) (f (addrState hS u) (addrByte S u)).val

/-- The canonical row of an output. -/
def outWord (o : Fin S → Symbol w8 → Bool) : List Bool :=
  (List.range (2 ^ tableAddress S)).map fun u => o (addrState hS u) (addrByte S u)

theorem length_rowWord (f : Fin S → Symbol w8 → Fin S) : (rowWord hS f).length = rowWidth S :=
  length_concatN fun _ _ => length_toBits ..

theorem length_outWord (o : Fin S → Symbol w8 → Bool) :
    (outWord hS o).length = 2 ^ tableAddress S := by simp [outWord]

private theorem addr_index (z : Fin S) (a : Symbol w8) :
    addrState hS (tableIndex z a) = z ∧ addrByte S (tableIndex z a) = a := by
  have hd : (tableIndex z a) / S = a.val := by
    rw [tableIndex, Nat.mul_add_div hS, Nat.div_eq_of_lt z.isLt, Nat.add_zero]
  have hm : (tableIndex z a) % S = z.val := by
    rw [tableIndex, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt z.isLt]
  exact ⟨Fin.ext hm, Fin.ext (by simp only [addrByte, hd]; exact Nat.mod_eq_of_lt a.isLt)⟩

theorem rowStep_rowWord (f : Fin S → Symbol w8 → Fin S) : rowStep hS (rowWord hS f) = f := by
  funext z a
  apply Fin.ext
  have hu := tableIndex_lt z a
  have hb := block_concatN (K := tableAddress S) (n := 2 ^ tableAddress S)
    (f := fun u => toBits (tableAddress S) (f (addrState hS u) (addrByte S u)).val)
    (fun _ _ => length_toBits ..) (tableIndex z a)
  rw [if_pos hu] at hb
  have maxState := Nat.le_pow_clog (by decide : 1 < 2) (S * 256)
  have small : (f z a).val < 2 ^ tableAddress S := by
    have := (f z a).isLt; unfold tableAddress; omega
  change val ((rowWord hS f).drop _ |>.take _) % S = _
  rw [show tableAddress S * tableIndex z a = tableIndex z a * tableAddress S from Nat.mul_comm ..]
  change val (block _ _ _) % S = _
  rw [rowWord, hb, val_toBits, (addr_index hS z a).1, (addr_index hS z a).2,
    Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (f z a).isLt]

theorem rowOut_outWord (o : Fin S → Symbol w8 → Bool) : rowOut (outWord hS o) = o := by
  funext z a
  have hu := tableIndex_lt z a
  rw [rowOut, outWord, List.getD_eq_getElem _ _ (by simpa using hu)]
  simp [(addr_index hS z a).1, (addr_index hS z a).2]

/-- A table word at index `t + 1` is its transition rows, then its output row. -/
theorem layerTableWord_rows {t : ℕ} (F : LayeredProgram (Symbol w8) S t) :
    layerTableWord hS F =
      (List.finRange t).flatMap (fun j => rowWord hS (F.step j)) ++ outWord hS F.out := by
  unfold layerTableWord
  apply congrArg₂ List.append
  · rw [SigabaNeo.Tape.concatN_mul, flatMap_finRange]
    apply concatN_congr
    intro j hj
    rw [dif_pos hj]
    apply concatN_congr
    intro u hu
    let W := 2 ^ tableAddress S
    have pos : 0 < W := Nat.two_pow_pos _
    have div : (j*W+u)/W = j := by
      rw [Nat.mul_comm j W, Nat.mul_add_div pos, Nat.div_eq_of_lt hu, Nat.add_zero]
    have mod : (j*W+u)%W = u := by
      rw [Nat.mul_comm j W, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hu]
    simp only [W] at div mod
    simp only [div, mod, tableEntry, dif_pos hj]
    rfl
  · apply List.map_congr_left
    intro u _
    simp only [tableEntry, lt_irrefl, dite_false]
    split <;> simp_all [addrState, addrByte]

/-- Read a program at index `t + 1` from a word, row by row. -/
def decodeLayers (t : ℕ) (C : List Bool) : LayeredProgram (Symbol w8) S t where
  step j := rowStep hS (readBits (rowWidth S) (C.drop (j.val * rowWidth S)))
  out := rowOut (readBits (2 ^ tableAddress S) (C.drop (t * rowWidth S)))

/-- Read a program at any index from a word. -/
def decode : (n : ℕ) → List Bool → Growing.Program S n
  | 0, C => (readBits 1 C).headD false
  | t+1, C => decodeLayers hS t C

theorem decodeLayers_encode {t : ℕ} (F : LayeredProgram (Symbol w8) S t) :
    decodeLayers hS t (layerTableWord hS F) = F := by
  have rows := layerTableWord_rows hS F
  have lens : ∀ j < t, (if h : j < t then rowWord hS (F.step ⟨j, h⟩) else []).length = rowWidth S := by
    intro j hj; rw [dif_pos hj]; exact length_rowWord ..
  rw [flatMap_finRange] at rows
  have total := length_concatN lens
  have step : (decodeLayers hS t (layerTableWord hS F)).step = F.step := by
    funext j
    change rowStep hS (readBits _ _) = _
    have hb := block_concatN lens j.val
    rw [if_pos j.isLt, dif_pos j.isLt] at hb
    have within : j.val * rowWidth S + rowWidth S ≤ t * rowWidth S := by
      have := Nat.mul_le_mul_right (rowWidth S) (show j.val + 1 ≤ t from j.isLt)
      rw [Nat.add_mul, one_mul] at this; exact this
    rw [readBits_of_le (by rw [rows]; simp [total]; omega), rows,
      List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega)]
    change rowStep hS (block _ _ _) = _
    rw [hb, rowStep_rowWord]
  have out : (decodeLayers hS t (layerTableWord hS F)).out = F.out := by
    change rowOut (readBits _ _) = _
    rw [rows, List.drop_left' total, readBits_of_le (by simp [length_outWord]),
      List.take_of_length_le (by simp [length_outWord]), rowOut_outWord]
  exact congrArg₂ LayeredProgram.mk step out

theorem decode_tableWord (n : ℕ) (F : Growing.Program S n) :
    decode hS n (tableWord hS n F) = F := by
  cases n with
  | zero => rfl
  | succ t => exact decodeLayers_encode hS F

/-- The blocks of a table word, each re-encoded through its decoding. -/
def tableBlocks : ℕ → List Block
  | 0 => [(0, 1, fun r => [r.headD false])]
  | t+1 => (List.finRange t).map (fun j => (j.val * rowWidth S, rowWidth S,
      fun r => rowWord hS (rowStep hS r))) ++
      [(t * rowWidth S, 2 ^ tableAddress S, fun r => outWord hS (rowOut r))]

theorem blocksWord_tableBlocks (n : ℕ) (C : List Bool) :
    blocksWord (tableBlocks hS n) C = tableWord hS n (decode hS n C) := by
  cases n with
  | zero => simp [tableBlocks, blocksWord, tableWord, decode]
  | succ t =>
    change _ = layerTableWord hS (decodeLayers hS t C)
    rw [layerTableWord_rows]
    simp [tableBlocks, blocksWord, List.flatMap_map, decodeLayers]

/-- A word is canonical exactly when it is the word of its decoding. -/
theorem canonical_iff (n : ℕ) (C : List Bool) :
    tableWord hS n (decode hS n C) = C ↔ ∃ F, tableWord hS n F = C := by
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨F, rfl⟩
    rw [decode_tableWord]

theorem tableBlocks_bounds (n : ℕ) :
    ∀ e ∈ tableBlocks hS n, e.1 ≤ n * rowWidth S ∧ e.2.1 ≤ rowWidth S + 2 ^ tableAddress S ∧
      ∀ r, (e.2.2 r).length ≤ rowWidth S + 2 ^ tableAddress S := by
  have one := Nat.one_le_two_pow (n := tableAddress S)
  cases n with
  | zero => simp [tableBlocks]; omega
  | succ t =>
    intro e he
    simp only [tableBlocks, List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with ⟨j, _, rfl⟩ | rfl
    · refine ⟨?_, by dsimp only; omega, fun r => by dsimp only; rw [length_rowWord]; omega⟩
      exact Nat.mul_le_mul_right _ (by omega)
    · exact ⟨Nat.mul_le_mul_right _ (by omega), by dsimp only; omega,
        fun r => by dsimp only; rw [length_outWord]; omega⟩

theorem length_tableBlocks (n : ℕ) : (tableBlocks hS n).length = max n 1 := by
  cases n with
  | zero => rfl
  | succ t => simp [tableBlocks]

end AdvancedEncryption.RingBTVW.TableRows
