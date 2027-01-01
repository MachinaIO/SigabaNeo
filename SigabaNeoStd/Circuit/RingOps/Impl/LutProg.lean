import SigabaNeoStd.Circuit.RingOps.Impl.LutMath
import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.Elem
import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.Rep
import SigabaNeoStd.Machines.ComponentMachine.BranchGate
import SigabaNeoStd.Machines.ComponentMachine.Unary
import SigabaNeoStd.Machines.Prog.RegMacros

/-!
# The program of `LutCoefs`

`LutCoefs⟨N, K, b, E⟩` maps a table `L` of `W = 2^b` entries of `E` bits and a mode bit to the
`W N` coefficients (`K` bits each) of `W` ring elements of `ℤ_{2^K − 1}[X]/(X^N + 1)`. By the
closed form of `SigabaNeoStd.Circuit.RingOps.Impl.LutMath`, the coefficient `t` of element `j` is
`Σ_{i<W} a'_i ind(v_{ij}, t)` with `a'_i = 2^{K−b} a_i` a residue modulo `2^K − 1` and
`v_{ij} = (e_i + k_j (2N − i) + N [k_j even ∧ 0 < i ≤ N]) mod 2N`, `k_j = g^j mod 2N`.

The program runs on 68 tapes (`0`–`3` the parameters `N K b E` in binary, `4` the table `L`, `5`
the mode bit) in four phases, all of them for `N, K ≥ 1`:

* `setup`: unary words of `N`, `K`, `b`, `E`, `W`, `2N`, `D = ⌊2N/W⌋`, `K − b`, binary words of
  `w = size N + 2` bits (`2N`, `N`, `1`, `0`), the masks of the Mersenne blocks, zero registers,
  and zero words of `W N K` (the output queue), `W w` and `W (K + 1)` cells (the tables);
* `table`: for each entry, Horner's rule over its `E` bits gives `e_i = L_i mod 2N` (binary) and
  `L_i mod (2^K − 1)` (a Mersenne register); the mode selects `(e_i, a_i) = (L_i, 1)` or
  `(0, L_i)`; `a_i` is doubled `K − b` times; both go to the end of their tables;
* `mainLoop`: for each `j < W` (with `k = k_j`, `NK = −k mod 2N`, the parity of `k`), for each
  `t < N`, the accumulator `P` gains, for each `i < W` (rotating the tables), `a_i` if
  `v_{ij} = t` and `−a_i` if `v_{ij} = t + N`, where `v_{ij} = e_i + O + N·flag` with the
  offset `O = k (2N − i) mod 2N` kept incrementally; `P` (canonical) goes to the end of the output
  queue; then `k := (1 + D) k mod 2N`;
* `fin`: the queue to tape `4`, every other tape from `5` on cleared.

Every bit branch of `table` and `mainLoop` chooses between programs of the same skeleton, so
those phases are oblivious; `setup` branches only on the public words of the parameters.
-/

namespace SigabaNeo.Circuit.RingOps.LutTM

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic

/-! ### Digit operations -/

/-- Bitwise exclusive or. -/
def xorOp : DigitOp := fun x y _ => (xor x y, false)

/-- All ones. -/
def oneOp : DigitOp := fun _ _ _ => (true, false)

/-- With the marker `0…01` as second word: every digit becomes the last digit of the first word. -/
def parOp : DigitOp := fun x y c => if y then (x, x) else (c, c)

/-! ### Tapes -/

/-- The number of tapes. -/
abbrev T : ℕ := 68

scoped notation "pN" => (0 : Fin 68)
scoped notation "pK" => (1 : Fin 68)
scoped notation "pb" => (2 : Fin 68)
scoped notation "pE" => (3 : Fin 68)
scoped notation "tL" => (4 : Fin 68)
scoped notation "tMd" => (5 : Fin 68)
scoped notation "tRem" => (6 : Fin 68)
scoped notation "tUc" => (7 : Fin 68)
scoped notation "tUt" => (8 : Fin 68)
scoped notation "tUN" => (9 : Fin 68)
scoped notation "tUK" => (10 : Fin 68)
scoped notation "tUb" => (11 : Fin 68)
scoped notation "tUE" => (12 : Fin 68)
scoped notation "tUW" => (13 : Fin 68)
scoped notation "tU2N" => (14 : Fin 68)
scoped notation "tUD" => (15 : Fin 68)
scoped notation "tUKb" => (16 : Fin 68)
scoped notation "tTw" => (17 : Fin 68)
scoped notation "tTa" => (18 : Fin 68)
scoped notation "tM2" => (19 : Fin 68)
scoped notation "tNw" => (20 : Fin 68)
scoped notation "tONEw" => (21 : Fin 68)
scoped notation "tZw" => (22 : Fin 68)
scoped notation "tKw" => (23 : Fin 68)
scoped notation "tNK" => (24 : Fin 68)
scoped notation "tTt" => (25 : Fin 68)
scoped notation "tTN" => (26 : Fin 68)
scoped notation "tO" => (27 : Fin 68)
scoped notation "tDp" => (28 : Fin 68)
scoped notation "tZf" => (29 : Fin 68)
scoped notation "tZT" => (30 : Fin 68)
scoped notation "tZ" => (31 : Fin 68)
scoped notation "tC2" => (32 : Fin 68)
scoped notation "tCj" => (33 : Fin 68)
scoped notation "tCt" => (34 : Fin 68)
scoped notation "tCi" => (35 : Fin 68)
scoped notation "tCl" => (36 : Fin 68)
scoped notation "tCe" => (37 : Fin 68)
scoped notation "tCb" => (38 : Fin 68)
scoped notation "tKa" => (39 : Fin 68)
scoped notation "tPar" => (40 : Fin 68)
scoped notation "tTOP" => (41 : Fin 68)
scoped notation "tLOW" => (42 : Fin 68)
scoped notation "tONEK" => (43 : Fin 68)
scoped notation "tNKs" => (44 : Fin 68)
scoped notation "tEw" => (45 : Fin 68)
scoped notation "tAw" => (46 : Fin 68)
scoped notation "tAn" => (47 : Fin 68)
scoped notation "tV" => (48 : Fin 68)
scoped notation "tD1" => (49 : Fin 68)
scoped notation "tD2" => (50 : Fin 68)
scoped notation "tP" => (51 : Fin 68)
scoped notation "tDk" => (52 : Fin 68)
scoped notation "tDs" => (53 : Fin 68)
scoped notation "tBt" => (54 : Fin 68)
scoped notation "tQ" => (55 : Fin 68)
scoped notation "tTE" => (56 : Fin 68)
scoped notation "tTA" => (57 : Fin 68)
scoped notation "tEH" => (58 : Fin 68)
scoped notation "tAH" => (59 : Fin 68)
scoped notation "tLc" => (60 : Fin 68)
scoped notation "tQz" => (61 : Fin 68)
scoped notation "tFx" => (62 : Fin 68)
scoped notation "tYd" => (63 : Fin 68)
scoped notation "tDw" => (64 : Fin 68)
scoped notation "tWb" => (65 : Fin 68)
scoped notation "tS1" => (66 : Fin 68)
scoped notation "tS2" => (67 : Fin 68)

/-! ### The innermost loop: one entry `i` for the coefficient `t` of element `j` -/

/-- `P := P + A` (as a `K + 1`-bit sum) if both sign bits are `0` (`v = t`), else `P := P`. -/
def condAdd (D1 D2 P A : Fin 68) : Prog 68 :=
  .ifBit D1 (.ifBit D2 (.prim (.carry keepOp P A)) (.prim (.carry keepOp P A)))
    (.ifBit D2 (.prim (.carry keepOp P A)) (add P A))

/-- Load `e_i` and `a_i` from the rotating tables. -/
def iLoad : Prog 68 := .seq (loadG tCl tTw tEw tTE) (loadG tCl tTa tAw tTA)

/-- `V := (e_i + O + N·flag) mod 2N`, and drop the flag. -/
def iV : Prog 68 := seqs (.prim (.copy tV tEw)) [
  addModB tV tO tM2 tDs,
  .ifBit tZ (add tV tNw) (.prim (.carry keepOp tV tNw)), condSub tV tM2 tDs,
  .prim (.tail tZ)]

/-- Half of `iAdd`: compare `v` with the word on `T` and add `A` to `P` on equality. -/
def iHalf (T A : Fin 68) : Prog 68 := seqs (.prim (.copy tD1 tV)) [
  sub tD1 T, .prim (.copy tD2 T), sub tD2 tV,
  condAdd tD1 tD2 tP A, maddRest tP tDk tTOP tLOW]

/-- Add `a_i` if `V = t`, and `−a_i` if `V = t + N`. -/
def iAdd : Prog 68 := seqs (iHalf tTt tAw) [
  .prim (.copy tAn tAw), .prim (.carry xorOp tAn tLOW), iHalf tTN tAn]

/-- `O := O − k mod 2N` while `i < 2N` (the counter `C2` is not blank). -/
def iOff : Prog 68 := seqs (.ifBlank tC2 (.prim (.copy tNKs tZw)) (.prim (.copy tNKs tNK))) [
  addModB tO tNKs tM2 tDp, .prim (.tail tC2)]

/-- Clear the scratch registers. -/
def iClr : Prog 68 := seqs (setZero tEw) [setZero tAw, setZero tV, setZero tD1, setZero tD2,
  setZero tAn, setZero tDk, setZero tNKs]

/-- One entry: load `e_i`, `a_i`; `V := (e_i + O + N·flag) mod 2N`; add `a_i` if `V = t`, `−a_i`
if `V = t + N`; `O := O − k mod 2N` while `i < 2N`; clear the scratch registers. -/
def iBody : Prog 68 := seqs iLoad [iV, iAdd, iOff, iClr]

/-- One coefficient `t` of element `j`: the loop over the entries, the canonical value to the end
of the output queue, `t := t + 1`. -/
def tBody : Prog 68 := seqs (.prim (.copy tTN tTt)) [
  add tTN tNw, .prim (.copy tC2 tU2N), .prim (.copy tZ tZT),
  cloop tCi tUW iBody,
  canonB tP tDk tONEK, push tP tP, swapG tCl tUK tQ tP tFx,
  add tTt tONEw,
  setZero tTN, .prim (.clear tC2), .prim (.clear tZ), setZero tDk, setZero tO]

/-- Before the coefficients of one element: `NK := −k mod 2N` and the sign word `ZT`
(`0 1^N` if `k` is even, else zeros). -/
def jPre : Prog 68 := seqs (.prim (.copy tNK tM2)) [
  sub tNK tKw, condSub tNK tM2 tDp,
  .prim (.copy tPar tKw), .prim (.carry parOp tPar tONEw),
  .prim (.copy tZT tZf), .ifBit tPar (setZero tZT) (.prim (.carry keepOp tZT tZT))]

/-- After the coefficients of one element: `k := (1 + D) k mod 2N`, the registers cleared. -/
def jPost : Prog 68 := seqs (.prim (.copy tKa tKw)) [
  cloop tCl tUD (addModB tKa tKw tM2 tDp), .prim (.copy tKw tKa),
  setZero tTt, setZero tNK, setZero tPar, setZero tKa, setZero tZT]

/-- One element `j`: `NK`, `ZT`, the loop over the coefficients, then `k := (1 + D) k mod 2N`. -/
def jBody : Prog 68 := seqs jPre [cloop tCt tUN tBody, jPost]

/-- The loop over the elements. -/
def mainLoop : Prog 68 := cloop tCj tUW jBody

/-! ### The tables -/

/-- One bit of an entry: `e := 2 e + bit mod 2N`, `a := 2 a + bit mod 2^K − 1`. -/
def bitStep : Prog 68 := seqs (.prim (.pop tL tBt)) [
  add tEH tEH, .ifBit tBt (add tEH tONEw) (.prim (.carry keepOp tEH tONEw)), condSub tEH tM2 tDs,
  dblB tAH tDk tTOP tLOW, cmaddB tBt tAH tONEK tDk tTOP tLOW,
  .prim (.clear tBt), setZero tDk]

/-- One entry: the `E` bits, the mode, the factor `2^{K − b}`, both values to their tables. -/
def eBody : Prog 68 := seqs (cloop tCb tUE bitStep) [
  .ifBit tMd (setZero tEH) (.prim (.carry keepOp tEH tEH)),
  .ifBit tMd (.prim (.carry keepOp tAH tONEK)) (.prim (.carry takeOp' tAH tONEK)),
  cloop tCl tUKb (.seq (dblB tAH tDk tTOP tLOW) (setZero tDk)),
  swapG tCl tTw tTE tEH tFx, swapG tCl tTa tTA tAH tFx]

/-- The loop over the entries. -/
def table : Prog 68 := cloop tCe tUW eBody

/-! ### The setup -/

/-- Unary words of the parameters. -/
def setU : Prog 68 := seqs (unaryB pN tRem tUc tUN tUt) [
  unaryB pK tRem tUc tUK tUt, unaryB pb tRem tUc tUb tUt, unaryB pE tRem tUc tUE tUt,
  .prim (.copy tM2 pN), .prim (.cons tM2 false), .prim (.snoc tM2 false),
  .prim (.snoc tWb true), cloop tCl tUb (.prim (.snoc tWb false)),
  unaryB tWb tRem tUc tUW tUt, unaryB tM2 tRem tUc tU2N tUt,
  .prim (.copy tYd tM2), dropBy tYd tUb tCl, .prim (.copy tDw tYd),
  .prim (.carry takeOp' tDw tM2),
  unaryB tDw tRem tUc tUD tUt]

/-- Templates, binary words, masks, registers. -/
def setW : Prog 68 := seqs (.prim (.copy tUKb tUK)) [
  dropBy tUKb tUb tCl,
  .prim (.copy tTw tM2), .prim (.carry oneOp tTw tTw),
  .prim (.copy tTa tUK), .prim (.snoc tTa true),
  .prim (.copy tZw tTw), setZero tZw,
  .prim (.copy tONEw tZw), .prim (.tail tONEw), .prim (.snoc tONEw true),
  .prim (.copy tNw pN), .prim (.cons tNw false), .prim (.cons tNw false),
  .prim (.copy tKw tONEw),
  .prim (.copy tTOP tUK), setZero tTOP, .prim (.cons tTOP true),
  .prim (.copy tLOW tUK), .prim (.cons tLOW false),
  .prim (.copy tONEK tUK), setZero tONEK, .prim (.snoc tONEK true),
  .prim (.copy tZf tUN), .prim (.cons tZf false),
  .prim (.copy tZT tZf), setZero tZT,
  .prim (.copy tNK tZw), .prim (.copy tTt tZw), .prim (.copy tTN tZw), .prim (.copy tO tZw),
  .prim (.copy tPar tZw), .prim (.copy tKa tZw), .prim (.copy tNKs tZw), .prim (.copy tEw tZw),
  .prim (.copy tV tZw), .prim (.copy tD1 tZw), .prim (.copy tD2 tZw), .prim (.copy tEH tZw),
  .prim (.copy tAw tTa), setZero tAw, .prim (.copy tAn tAw), .prim (.copy tDk tAw),
  .prim (.copy tP tAw), .prim (.copy tAH tAw)]

/-- Zero words: `0^{N K}` on `S1`, then `0^{W N K}` (`Qz`, `Q`), `0^{W w}` (`TE`),
`0^{W (K+1)}` (`TA`), and the copy of `L`. -/
def setZ : Prog 68 := seqs (.prim (.copy tS2 tUN)) [
  rep tS2 tUK tCl tS1 false,
  .prim (.copy tS2 tUW), rep tS2 tS1 tCl tQz false, .prim (.copy tQ tQz),
  .prim (.copy tS2 tUW), rep tS2 tTw tCl tTE false,
  .prim (.copy tS2 tUW), rep tS2 tTa tCl tTA false,
  .prim (.clear tS1), .prim (.copy tLc tL)]

def setup : Prog 68 := seqs setU [setW, setZ]

/-! ### The end -/

/-- The output queue to tape `4`; every tape from `5` on cleared. -/
def fin : Prog 68 :=
  seqs (.prim (.copy tL tQ)) (List.ofFn fun i : Fin 63 => .prim (.clear ⟨i.val + 5, by omega⟩))

/-- The whole program, for `N, K ≥ 1`. The copy of `L` (which keeps every primitive of the
tables at least `W E` long) and the unary word of `E` are dropped before the main loop, whose
primitives then sweep words of `O(W N K + W w + N)` cells. -/
def prog : Prog 68 := seqs setup [table, .prim (.clear tLc), .prim (.clear tUE), mainLoop, fin]

/-! ### Well-formedness -/

theorem wf_prog : prog.WF := wf_of_wfB (by decide)

theorem coinFree_prog : prog.CoinFree := rfl

theorem noGrow_table : table.NoGrow := by decide
theorem noGrow_mainLoop : mainLoop.NoGrow := by decide

end SigabaNeo.Circuit.RingOps.LutTM
