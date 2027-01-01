import SigabaNeoStd.Machines.ComponentMachine.RingParser.Pass2Blocks

/-!
# The check pass: the program

`pass2 : Prog 35`; the tape table is in `SigabaNeoStd.Machines.ComponentMachine.RingParser.Pass2Blocks`.
The program first writes its constant words (`templates`, the only part that lengthens words by
`snoc`/`cons`), then sets up the cursor and the registers (`init`), checks the `m` ring elements
(`elem`), the closing chunk of the matrix, the `m N` values (`value`), and writes the verdict
(`fin`). Every bit branch chooses between programs of the same shape (`oblB_pass2`).
-/

namespace SigabaNeo.ComponentMachines.RingParser

namespace Pass2

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.Words
open scoped Prog

/-- A digit operation as a primitive. -/
abbrev car (f : DigitOp) (i j : Fin 35) : Prog 35 := prim (.carry f i j)
/-- `f := [s i = s j]`. -/
abbrev eqp (i j f : Fin 35) : Prog 35 := prim (.eq i j f)

/-- `for |s t| - 1` rounds: the counter `c` is a copy of `t` without its first bit. -/
def forP (c t : Fin 35) (body : Prog 35) : Prog 35 := cp c t ⨾ tl c ⨾ loop c body

/-- `n + 1` ones on the blank tape `i`. -/
def fillT (i : Fin 35) (n : ℕ) : Prog 35 := repP (prim (.snoc i true)) n

/-- The constant words `1^2, 1^4, 1^8, 1^16, [1], [0]` (tapes `13`–`18`). -/
def templates : Prog 35 :=
  fillT 13 1 ⨾ fillT 14 3 ⨾ fillT 15 7 ⨾ fillT 16 15 ⨾ prim (.cons 17 true) ⨾ prim (.cons 18 false)

/-- `1^K`, `1^|CL|`, the cursor, `BAD := [0]`, zero registers `A`, `B` of the widths of `R0`, `BV`,
and the word `TNK` of `N K` bits (the last `N K` bits of `R0`). -/
def init : Prog 35 :=
  cp 11 3 ⨾ car oneAllOp 11 11 ⨾ cp 12 0 ⨾ car oneAllOp 12 12 ⨾ cp 9 0 ⨾ cp 10 18 ⨾
    cp 6 4 ⨾ setZero 6 ⨾ cp 7 5 ⨾ setZero 7 ⨾
    cp 34 4 ⨾ forP 30 1 (forN 31 2 (forN 32 3 (tl 34)))

/-- **One chunk** with presence flag `g`, last cell bit `b` and the template `O = 1^(2L)`:
`P := 1^(2L-1) b`, compare, update `BAD`, move the cursor `2L` cells if `g`. -/
def chunk (g b O : Fin 35) (L : ℕ) : Prog 35 :=
  cp 25 O ⨾ push 25 b ⨾ cp 26 O ⨾ car takeOp' 26 9 ⨾ eqp 26 25 27 ⨾
    cp 26 O ⨾ car takeOp' 26 12 ⨾ eqp 26 O 28 ⨾ car andOp 27 28 ⨾ car notAndOp 27 g ⨾
    car orOp 10 27 ⨾ repP (condPush g 9 9) (2 * L - 1) ⨾ clr 25 ⨾ clr 26 ⨾ clr 27 ⨾ clr 28

/-- One bit of a register: pop it and its presence flag, check its chunk. -/
def bitB (O : Fin 35) (L : ℕ) : Prog 35 := pp 21 23 ⨾ pp 22 24 ⨾ chunk 24 23 O L ⨾ clr 23 ⨾ clr 24

/-- Reduce the first register of the row buffer modulo `2^K - 1`. -/
def redFirst : Prog 35 :=
  takeW 21 11 19 ⨾ eqp 21 11 27 ⨾ condCarry 27 19 20 andNotOp keepOp ⨾ clr 21 ⨾ clr 27

/-- An entry: the first register of the row buffer, its `K` bit chunks, its closing chunk; then the
buffer is rotated by one register. -/
def entry : Prog 35 :=
  takeW 21 11 19 ⨾ cp 22 21 ⨾ car sufOp 22 22 ⨾ forN 33 3 (bitB 16 8) ⨾ chunk 17 18 15 4 ⨾
    rotW 33 3 19

/-- A row: its first register to `A`, its entries, its closing chunk; then the buffer becomes the
next row (`negrot`). -/
def row : Prog 35 :=
  takeW 29 11 19 ⨾ outW 32 3 6 29 ⨾ forN 32 2 entry ⨾ chunk 17 18 14 2 ⨾
    forP 32 2 (rotW 33 3 19) ⨾ car xorOp 19 20 ⨾ redFirst

/-- A ring element: load its row `0` from `R0` into the buffer, reduce it, its `N` rows. -/
def elem : Prog 35 :=
  cp 19 34 ⨾ forN 31 2 (forN 32 3 (push 19 4 ⨾ push 4 4)) ⨾ cp 20 19 ⨾ car takeOp' 20 11 ⨾
    forN 31 2 (redFirst ⨾ rotW 32 3 19) ⨾ forN 31 2 row ⨾ clr 19 ⨾ clr 20

/-- A value: the first register of `BV` (then rotated), reduced, to `B`, its chunks. -/
def value : Prog 35 :=
  takeW 21 11 5 ⨾ rotW 32 3 5 ⨾ eqp 21 11 27 ⨾ condCarry 27 21 21 zeroOp keepOp ⨾ clr 27 ⨾
    cp 29 21 ⨾ outW 32 3 7 29 ⨾ cp 22 21 ⨾ car sufOp 22 22 ⨾ forN 32 3 (bitB 14 2) ⨾
    chunk 17 18 13 1

/-- The verdict, then blank scratch tapes. -/
def fin : Prog 35 :=
  cp 8 10 ⨾ car norOp 8 9 ⨾ clr 9 ⨾ clr 10 ⨾ clr 11 ⨾ clr 12 ⨾ clr 13 ⨾ clr 14 ⨾ clr 15 ⨾
    clr 16 ⨾ clr 17 ⨾ clr 18 ⨾ clr 34

/-- Everything after the constant words. -/
def main : Prog 35 :=
  init ⨾ forN 30 1 elem ⨾ chunk 17 18 13 1 ⨾ forN 30 1 (forN 31 2 value) ⨾ fin

end Pass2

open Pass2 in
/-- **The check pass** (tapes: see `Pass2Blocks`). -/
def pass2 : SigabaNeo.Tape.Prog 35 := .seq templates main

namespace Pass2

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.Words

theorem wf_pass2 : pass2.WF := wf_of_wfB (by decide)

theorem coinFree_pass2 : pass2.CoinFree := rfl

theorem oblB_pass2 : oblB pass2 = true := by decide

theorem obl_pass2 : pass2.Obl := obl_of_oblB oblB_pass2

theorem f1_main : F1 main := by decide

end Pass2

end SigabaNeo.ComponentMachines.RingParser
