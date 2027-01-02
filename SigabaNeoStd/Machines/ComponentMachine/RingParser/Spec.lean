import SigabaNeoStd.Machines.Prog.Det

/-!
# A cursor parser for framed coefficient words: the pure model

The machine of `ParseInst` (the reduction's parser of circular Ring-LWE instance words) reads its
input word through a *cell word* and a *cursor*, and its two passes are modelled here as pure
functions on lists. Everything is data-oblivious: the cursor moves by rotating the cell word, and
every conditional step is a choice between results of the same length.

**Cells.** The word `w` (the first `l` bits of the input `x`) becomes the cell word
`cellsOf w junk`: one cell `[true, b]` per bit `b` of `w`, one cell `[false, b]` per bit of the rest
`junk` of the input, and a final cell `[false, false]`. The cursor is a rotation of the cell word:
the tape holds `rotL (2 i) cells` when the cursor is at cell `i`.

**Checking (`emit`).** The check pass compares `w` with a word given as a list of *chunks*
`(g, u)`: if `g`, the next `|u|` cells must be the valid cells of `u` (`fr u`), else `bad` is set;
then the cursor moves past them. Chunks with `g = false` are skipped. `okOf` is `true` when no check
failed and the cursor is at an invalid cell, i.e. the emitted word is exactly `w`.

**The words.** `p2chunks N r0s bvs` is the chunk list of the registry's encoding of a ring-level
pair (`SigabaNeo.Lattices.encodeRing`): for each ring element, given by the `N` entries `r0` of row
`0` of its negacyclic matrix (each a register of `K` bits, least significant first), the `N` rows
`negrot^[j] r0` (`j < N`) with every entry framed three times (`entryChunks`), then the values
`bvs`, framed once (`bChunks`). Registers are reduced modulo `2^K − 1` first (`red`). The
coefficients the pass outputs are `aOut` (column `0` of every row) and `bOut`.

**Reading (`rd3`, `rd1`).** The read pass extracts the registers `r0s` and `bvs` of a word with a
cursor, without checking anything (`p1`); it is correct on encoded words, which is all the check
needs.
-/

namespace SigabaNeo.ComponentMachines.RingParser

open SigabaNeo.Tape

/-! ### Words, cells and the cursor -/

/-- Cyclic rotation to the left by `n` bits (`List.rotate`; `l.drop n ++ l.take n` for
`n ≤ |l|`), as `n` single rotations of the machine. -/
def rotL (n : ℕ) (l : List Bool) : List Bool := l.rotate n

/-- The valid cells of a word: `[true, b]` per bit. -/
def fr (l : List Bool) : List Bool := l.flatMap fun b => [true, b]

/-- **The cell word** of a word `w` followed by the rest `junk` of the input. -/
def cellsOf (w junk : List Bool) : List Bool :=
  fr w ++ junk.flatMap (fun b => [false, b]) ++ [false, false]

/-- Bit `d` of a word (`false` beyond its end). -/
def bitAt (d : ℕ) (l : List Bool) : Bool := l.getD d false

/-- Shift a bit in at the end of a register, dropping its first bit. -/
def shiftIn (v : List Bool) (b : Bool) : List Bool := (v ++ [b]).tail

/-- The bits `0, …, K − 1` of `x`, least significant first. -/
def lsbW (K x : ℕ) : List Bool := (List.range K).map x.testBit

/-- The value of a register, least significant bit first. -/
def lsbVal (l : List Bool) : ℕ := l.foldr (fun b acc => b.toNat + 2 * acc) 0

/-! ### The check pass -/

/-- The state of the check pass: a check failed (`bad`), and the rotated cell word. -/
structure ES where
  bad : Bool
  c : List Bool

/-- **One chunk**: if `g`, check that the cells at the cursor are `fr u` and move past them. -/
def emit (g : Bool) (u : List Bool) (s : ES) : ES :=
  ⟨s.bad || (g && decide (s.c.take (2 * u.length) ≠ fr u)),
    if g then rotL (2 * u.length) s.c else s.c⟩

/-- A list of chunks, in order. -/
def emits (l : List (Bool × List Bool)) (s : ES) : ES :=
  l.foldl (fun s gu => emit gu.1 gu.2 s) s

/-- The word of a list of chunks. -/
def emitted (l : List (Bool × List Bool)) : List Bool := (l.filter (·.1)).flatMap (·.2)

/-- **The verdict**: no check failed and the cursor is at an invalid cell. -/
def okOf (s : ES) : Bool := !s.bad && !hd s.c

/-- `b_t ∨ b_{t+1} ∨ …` for every position `t`: whether bit `t` of a register (least significant
first) is below its most significant `1`, i.e. inside `Nat.bits` of its value. -/
def sufOr : List Bool → List Bool
  | [] => []
  | b :: l => (b || l.any id) :: sufOr l

/-- The chunks of an entry of the matrix (framed three times): `1111111b` for every bit `b` of
`Nat.bits`, then the closing `1110`. -/
def entryChunks (x : List Bool) : List (Bool × List Bool) :=
  (List.zip (sufOr x) x).map (fun pe => (pe.1, [true, true, true, true, true, true, true, pe.2])) ++
    [(true, [true, true, true, false])]

/-- The chunks of a value (framed once): `1b` for every bit `b` of `Nat.bits`, then `0`. -/
def bChunks (x : List Bool) : List (Bool × List Bool) :=
  (List.zip (sufOr x) x).map (fun pe => (pe.1, [true, pe.2])) ++ [(true, [false])]

/-- Reduction modulo `2^K − 1` of a register of `K` bits: all ones become all zeros. -/
def red (x : List Bool) : List Bool := if x.all id then x.map (fun _ => false) else x

/-- Negation modulo `2^K − 1` of a reduced register: the complement, reduced. -/
def negF (x : List Bool) : List Bool := red (x.map not)

/-- One negacyclic rotation of a row: the last entry, negated, in front. -/
def negrot (row : List (List Bool)) : List (List Bool) :=
  match row.getLast? with
  | none => []
  | some y => negF y :: row.dropLast

/-- The `N` rows of the negacyclic matrix with row `0` equal to `r0`. -/
def rowsOf (N : ℕ) (r0 : List (List Bool)) : List (List (List Bool)) :=
  (List.range N).map fun j => negrot^[j] r0

/-- The chunks of the rows of one ring element: every entry, then the closing `10` of the row. -/
def blockChunks (N : ℕ) (r0 : List (List Bool)) : List (Bool × List Bool) :=
  (rowsOf N (r0.map red)).flatMap fun row => row.flatMap entryChunks ++ [(true, [true, false])]

/-- **The chunks of the check pass**: the rows of every ring element, the closing `0` of the
matrix, the values. -/
def p2chunks (N : ℕ) (r0s : List (List (List Bool))) (bvs : List (List Bool)) :
    List (Bool × List Bool) :=
  r0s.flatMap (blockChunks N) ++ [(true, [false])] ++ bvs.flatMap fun x => bChunks (red x)

/-- The coefficients of the ring elements: column `0` of every row. -/
def aOut (N : ℕ) (r0s : List (List (List Bool))) : List (List Bool) :=
  r0s.flatMap fun r0 => (rowsOf N (r0.map red)).map fun row => row.headD []

/-- The values. -/
def bOut (bvs : List (List Bool)) : List (List Bool) := bvs.map red

/-- **The verdict of the check pass** on a cell word. -/
def checkOk (N : ℕ) (r0s : List (List (List Bool))) (bvs : List (List Bool))
    (cells : List Bool) : Bool :=
  okOf (emits (p2chunks N r0s bvs) ⟨false, cells⟩)

/-! ### The read pass -/

/-- The state of the read pass: the entry is still open (`alive`), the rotated cell word, and the
register of the entry. -/
structure RS where
  alive : Bool
  c : List Bool
  v : List Bool

/-- One bit slot of an entry framed three times: the chunk `1111111b` (cell `3` holds `1`) or the
closing `1110` (cell `3` holds `0`). -/
def rd3 (s : RS) : RS :=
  let a := s.alive && bitAt 7 s.c
  ⟨a, if a then rotL 16 s.c else s.c, shiftIn s.v (a && bitAt 15 s.c)⟩

/-- One bit slot of a value framed once: the chunk `1b` (cell `0` holds `1`) or the closing `0`. -/
def rd1 (s : RS) : RS :=
  let a := s.alive && bitAt 1 s.c
  ⟨a, if a then rotL 4 s.c else s.c, shiftIn s.v (a && bitAt 3 s.c)⟩

/-- An entry: `K` slots, then past its closing `1110`. -/
def readE (K : ℕ) (c : List Bool) : List Bool × List Bool :=
  let s := rd3^[K] ⟨true, c, List.replicate K false⟩
  (s.v, rotL 8 s.c)

/-- A value: `K` slots, then past its closing `0`. -/
def readB (K : ℕ) (c : List Bool) : List Bool × List Bool :=
  let s := rd1^[K] ⟨true, c, List.replicate K false⟩
  (s.v, rotL 2 s.c)

/-- `n` entries. -/
def readEs (K : ℕ) : ℕ → List Bool → List (List Bool) × List Bool
  | 0, c => ([], c)
  | n + 1, c =>
    let e := readE K c
    let r := readEs K n e.2
    (e.1 :: r.1, r.2)

/-- A row of `N` entries, then past its closing `10`. -/
def readRow (K N : ℕ) (c : List Bool) : List (List Bool) × List Bool :=
  let r := readEs K N c
  (r.1, rotL 4 r.2)

/-- The `N` rows of a ring element: row `0` is kept. -/
def readBlock (K N : ℕ) (c : List Bool) : List (List Bool) × List Bool :=
  let r := readRow K N c
  (r.1, (fun c => (readRow K N c).2)^[N - 1] r.2)

/-- `m` ring elements. -/
def readBlocks (K N : ℕ) : ℕ → List Bool → List (List (List Bool)) × List Bool
  | 0, c => ([], c)
  | m + 1, c =>
    let e := readBlock K N c
    let r := readBlocks K N m e.2
    (e.1 :: r.1, r.2)

/-- `n` values. -/
def readBs (K : ℕ) : ℕ → List Bool → List (List Bool) × List Bool
  | 0, c => ([], c)
  | n + 1, c =>
    let e := readB K c
    let r := readBs K n e.2
    (e.1 :: r.1, r.2)

/-- **The read pass** over `m` ring elements of degree `N`, entries of `K` bits: row `0` of each
ring element and the values. -/
def p1 (m N K : ℕ) (cells : List Bool) : List (List (List Bool)) × List (List Bool) :=
  let r := readBlocks K N m cells
  ((r.1), (readBs K (m * N) (rotL 2 r.2)).1)

/-! ### The output layout

The rows of the instance word are the coordinates of a circular instance along `Bridge.ρ`: rows
`0, …, mb + K − 1` the columns of `B`, row `mb + K` the vector `d`, then `K · 2b` plain helper rows
(`(k, (1, i))` at `mb + K + 1 + i · 2b + j`) and `K · 2b` key rows (`(k, (0, i))` at
`mb + K + 1 + K · 2b + i · 2b + j`), with the helper `k = (j / 2, j % 2)`. The ports list the
columns of `B`, then `d`, then the helper coordinates `(k, (r, i))` with `k` outer, then `r`, then
`i`. -/

variable {α : Type}

/-- The `N` registers of row `r`. -/
def rowAt (N : ℕ) (l : List α) (r : ℕ) : List α := (l.drop (r * N)).take N

/-- The registers of the helper coordinates, in the order of the ports. -/
def hOrder (mb K b N : ℕ) (l : List α) : List α :=
  (List.range (2 * b)).flatMap fun j =>
    [mb + K + 1 + K * (2 * b), mb + K + 1].flatMap fun base =>
      (List.range K).flatMap fun i => rowAt N l (base + i * (2 * b) + j)

/-- **The registers of the six ports** `aB, vB, ad, vd, aH, vH` from the coefficients `a` and the
values `v` (registers, row-major). -/
def portRegs (mb K b N : ℕ) (a v : List α) : List (List α) :=
  [a.take ((mb + K) * N), v.take ((mb + K) * N), rowAt N a (mb + K), rowAt N v (mb + K),
    hOrder mb K b N a, hOrder mb K b N v]

theorem portRegs_map {β : Type} (mb K b N : ℕ) (a v : List β) (f : β → α) :
    (portRegs mb K b N a v).map (List.map f) = portRegs mb K b N (a.map f) (v.map f) := by
  simp [portRegs, hOrder, rowAt, List.map_take, List.map_drop,
    List.map_flatMap]

theorem take_mul_eq (L : List α) (N : ℕ) (n : ℕ) :
    L.take (n * N) = (List.range n).flatMap fun r => rowAt N L r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, List.take_add, ih, List.range_succ, List.flatMap_append]
    simp [rowAt]

theorem rowAt_flatMap {β : Type} (l : List β) (f : β → List α) (N : ℕ)
    (hf : ∀ a ∈ l, (f a).length = N) (r : ℕ) (hr : r < l.length) :
    rowAt N (l.flatMap f) r = f l[r] := by
  induction l generalizing r with
  | nil => simp at hr
  | cons a l ih =>
    have ha := hf a (by simp)
    rw [rowAt, List.flatMap_cons]
    cases r with
    | zero =>
      simp only [Nat.zero_mul, List.drop_zero, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    | succ r =>
      rw [show (r + 1) * N = (f a).length + r * N by rw [ha]; ring, List.drop_append,
        List.getElem_cons_succ, List.drop_eq_nil_of_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left]
      exact ih (fun b hb => hf b (by simp [hb])) r (by simp at hr; omega)

end SigabaNeo.ComponentMachines.RingParser
