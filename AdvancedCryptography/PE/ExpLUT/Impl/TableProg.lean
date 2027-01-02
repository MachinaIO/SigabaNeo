import PE.ExpLUT.Impl.TableSpec
import SigabaNeoStd.Circuit.Ops.Basic
import SigabaNeoStd.Machines.ComponentMachine.TableLoops
import SigabaNeoStd.Machines.ComponentMachine.Words.Cond

/-!
# The program of the `TableParse` machine

`TableParse⟨S, b, T, M, Wl⟩` on `48` tapes. With `A = tableAddress S`, `P = 2^A`, `C = 256 S`,
`t = T - 1`, the machine reads the word `w` (cut at `l`) once, block by block, in the order of the
table word (`TableSpec`):

* for each layer `i < t`: the `C` canonical blocks (value `V` of `A` bits, entry `V mod S` by
  long division, the check `V < S`, the entry stored in the register `R`), the `P - C` padded
  blocks (compared with the entries of `R` from the first), then `2^b` emitted entries (`R`
  read cyclically, each entry cut to `b` bits and shifted into the register `tab`);
* the output layer: the same with single bits as blocks;
* the verdict (length `t P A + P`, no failed check) and the modes `0^t 1`.

`T = 0` and `S = 0` have their own short programs (`degT0`, `degS0`: zero outputs).

| tape | content | tape | content |
| --- | --- | --- | --- |
| `0`–`4` | `S b T M Wl` | `5` `6` | `w`, `l` |
| `7` | `1^(A+1)` | `8` | `1^A` |
| `9` | `0^(A+1)` | `10` | `0^A 1` |
| `11` | `S` in `A + 1` bits | `12` | `1^C` |
| `13` | `1^(P-C)` | `14` | `1^(2^b)` |
| `15` | `1^t` (`1^T` at first) | `16` | `0^b` |
| `17` | `1^b` | `18` `19` | public scratch |
| `20` `21` | scratch | `22` | the stream of `w` |
| `23` | countdown of `l` | `24` `25` | `0`, `1` of width `Wl` |
| `26` | the passed cut `e` | `27` | short word `sh` |
| `28` | failed check `bad` | `29` | the last bit read |
| `30` | popped bit | `31` `32` | flags |
| `33` | `tab` | `34` | `R` |
| `35` | cursor | `36` | block value `v` |
| `37` | power of two | `38` | remainder / chunk |
| `39` | copy of `v` | `40` | emitted entry |
| `41` | scratch of `condSub` | `42`–`45` | counters |
| `46` | blank | `47` | the modes |

The public tapes (`PP`) are `0`, `1`, `2`, `18`, `19`: only they are branched on by bit.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Words SigabaNeo.ComponentMachines.TableLoops
open scoped Prog

namespace TableTM

abbrev Pm (p : Prim 48) : Prog 48 := .prim p

/-! ### The prelude -/

/-- `1^A` on tape `8`: `A = size (S - 1) + 8`. -/
def preA : Prog 48 :=
  seqs (cp 18 0)
    [cp 19 0, Pm (.carry oneOp 19 19), Pm (.carry subBit 18 19), clr 19, skipZ 18 0 20,
     cp 8 18, Pm (.carry oneAllOp 8 8), Pm (.snoc 8 true), Pm (.snoc 8 true), Pm (.snoc 8 true),
     Pm (.snoc 8 true), Pm (.snoc 8 true), Pm (.snoc 8 true), Pm (.snoc 8 true),
     Pm (.snoc 8 true), clr 18]

/-- `1^(A+1)`, `0^(A+1)`, `0^A 1`. -/
def preB : Prog 48 :=
  seqs (cp 7 8) [Pm (.snoc 7 true), cp 9 7, Pm (.carry zeroOp 9 9), cp 10 9, Pm (.carry oneOp 10 10)]

/-- `S` in `A + 1` bits on tape `11`. -/
def preS : Prog 48 :=
  seqs (cp 11 0) [cp 20 7, dropBy 20 0 21, loop 20 (Pm (.cons 11 false))]

/-- `1^C` on tape `12`. -/
def preC : Prog 48 :=
  seqs (cp 18 0)
    [Pm (.snoc 18 false), Pm (.snoc 18 false), Pm (.snoc 18 false), Pm (.snoc 18 false),
     Pm (.snoc 18 false), Pm (.snoc 18 false), Pm (.snoc 18 false), Pm (.snoc 18 false),
     unaryB 18 19 20 12 21, clr 18]

/-- `1^(P - C)` on tape `13`. -/
def preP : Prog 48 :=
  seqs (Pm (.cons 13 true)) [forN 20 8 (dbl 13 21), dropBy 13 12 20]

/-- `1^b` on tape `17`, `1^(2^b)` on tape `14`. -/
def preU : Prog 48 :=
  seqs (unaryB 1 19 20 17 21) [Pm (.cons 14 true), forN 20 17 (dbl 14 21)]

/-- `0^b` on tape `16`. -/
def preZ : Prog 48 := seqs (cp 16 17) [Pm (.carry zeroOp 16 16)]

/-- `1^T` on tape `15`. -/
def preT : Prog 48 := unaryB 2 19 20 15 21

/-- `tab := 0^(T 2^b b)`. -/
def preTab : Prog 48 := forN 42 15 (forN 43 14 (forN 44 17 (Pm (.snoc 33 false))))

/-- `R := 0^(C (A + 1))`. -/
def preR : Prog 48 := forN 43 12 (forN 44 7 (Pm (.snoc 34 false)))

/-- The stream, the countdown and its constants, the flags. -/
def preD : Prog 48 :=
  seqs (cp 22 5)
    [cp 23 6, cp 24 6, Pm (.carry zeroOp 24 24), cp 25 24, Pm (.carry oneOp 25 25),
     Pm (.cons 26 false), Pm (.cons 27 false), Pm (.cons 28 false), Pm (.cons 29 false)]

/-- The prelude of the main program. -/
def pre : Prog 48 :=
  seqs preA [preB, preS, preC, preP, preU, preZ, preT, preTab, tl 15, preR, preD]

/-! ### Reading the word -/

/-- Read the bit at the current position: the last bit read on tape `29`, `false` past the cut
or the end; `e`, `sh` and the countdown updated. -/
def rd : Prog 48 :=
  seqs (pp 22 30)
    [Pm (.eq 23 24 31), Pm (.carry orOp 31 26), cp 26 31, Pm (.carry subBit 23 25),
     Pm (.eq 30 46 32), Pm (.carry orOp 32 31), Pm (.carry orOp 27 32),
     Pm (.carry andNotOp 30 31), push 29 30, clr 30, clr 31, clr 32]

/-- One bit of a block: `v := v + bit · pw`, `pw := 2 pw`. -/
def bitBody : Prog 48 := seqs rd [condCarry 29 36 37 addBit keepOp, sin false 37]

/-- The value of the next block of `A` bits on tape `36`. -/
def blockRead : Prog 48 := seqs (cp 36 9) [cp 37 10, forN 44 8 bitBody]

/-- `r := v mod S` by long division over the `A + 1` bits of `v`. -/
def divide : Prog 48 :=
  seqs (cp 38 9) [cp 39 36, forN 44 7 (seqs (push 38 39) [tl 39, condSub 38 11 41])]

/-- `bad := bad ∨ (r ≠ v)`. -/
def checkV : Prog 48 := seqs (Pm (.eq 38 36 31)) [Pm (.carry orNotOp 28 31), clr 31]

/-- A canonical block: its value, its entry, the check, the entry into `R`. -/
def canonBody : Prog 48 := seqs blockRead [divide, checkV, moveBits 34 38 45, clr 36, clr 37]

/-- Move the next `A + 1` bits of the cursor into the register `reg`. -/
def chunk (reg : Fin 48) : Prog 48 := forN 44 7 (seqs (pp 35 30) [push reg 30, clr 30])

/-- A padded block: its value against the next entry of the cursor. -/
def padBody : Prog 48 := seqs blockRead [cp 38 9, chunk 38, checkV, clr 38, clr 36, clr 37]

/-- One emitted entry: the next entry of `R` (cyclically), cut to `b` bits, into `tab`. -/
def emitBody : Prog 48 :=
  seqs (.ifBlank 35 (cp 35 34) (nop 35)) [cp 40 16, chunk 40, moveBits 33 40 45]

/-- One transition layer. -/
def layerBody : Prog 48 :=
  seqs (forN 43 12 canonBody) [cp 35 34, forN 43 13 padBody, clr 35, forN 43 14 emitBody]

/-- The transition layers. -/
def layers : Prog 48 := forN 42 15 layerBody

/-- A canonical output bit: the entry `0^A x` into `R`. -/
def outCanon : Prog 48 := seqs rd [cp 38 9, push 38 29, moveBits 34 38 45]

/-- A padded output bit against the next entry of the cursor. -/
def outPad : Prog 48 :=
  seqs rd [cp 36 9, push 36 29, cp 38 9, chunk 38, checkV, clr 38, clr 36]

/-- The output layer. -/
def outLayer : Prog 48 :=
  seqs (forN 43 12 outCanon) [cp 35 34, forN 43 13 outPad, clr 35, forN 43 14 emitBody]

/-- The verdict on tape `32`, the modes on tape `47`. -/
def fin : Prog 48 :=
  seqs (Pm (.eq 23 24 31))
    [Pm (.carry orOp 31 26), Pm (.eq 22 46 32), Pm (.carry orOp 32 31),
     Pm (.carry andNotOp 32 28), Pm (.carry andNotOp 32 27), cp 47 15,
     Pm (.carry zeroOp 47 47), Pm (.snoc 47 true)]

/-- The main program (`S > 0`, `T > 0`). -/
def main : Prog 48 := seqs pre [layers, outLayer, fin]

/-! ### Degenerate parameters and the outputs -/

/-- `T = 0`: the verdict `0`, empty tables and modes. -/
def degT0 : Prog 48 := Pm (.cons 32 false)

/-- `S = 0`: the verdict `0`, zero tables and modes, and a padding loop of `T 2^b (b + 1)`
rounds over the long words (the time of writing the tables). -/
def degS0 : Prog 48 :=
  seqs preU
    [preT, preTab, cp 47 15, Pm (.carry zeroOp 47 47), cp 20 17, Pm (.snoc 20 true),
     forN 42 15 (forN 43 14 (forN 44 20 (nop 46))), clr 20, Pm (.cons 32 false)]

/-- The verdict, the tables and the modes on tapes `32`, `33`, `47`. -/
def body : Prog 48 := .ifBlank 2 degT0 (.ifBlank 0 degS0 main)

/-- The outputs on the first tapes, the rest cleared. -/
def outp : Prog 48 :=
  seqs (cp 0 32)
    [cp 1 33, cp 2 47, clr 3, clr 4, clr 5, clr 6, clr 7, clr 8, clr 9, clr 10, clr 11, clr 12,
     clr 13, clr 14, clr 15, clr 16, clr 17, clr 18, clr 19, clr 20, clr 21, clr 22, clr 23,
     clr 24, clr 25, clr 26, clr 27, clr 28, clr 29, clr 30, clr 31, clr 32, clr 33, clr 34,
     clr 35, clr 36, clr 37, clr 38, clr 39, clr 40, clr 41, clr 42, clr 43, clr 44, clr 45,
     clr 46, clr 47]

/-- The program. -/
def prog : Prog 48 := body ⨾ outp

/-- The public tapes. -/
def PP : Finset (Fin 48) := {0, 1, 2, 18, 19}

end TableTM

end AdvancedCryptography.ExpLUT.Arch
