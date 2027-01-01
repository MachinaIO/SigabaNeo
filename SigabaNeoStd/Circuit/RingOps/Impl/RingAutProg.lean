import SigabaNeoStd.Circuit.RingOps.Component
import SigabaNeoStd.Machines.ComponentMachine.Automorphism.Blocks
import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.Rep
import SigabaNeoStd.Machines.ComponentMachine.Unary

/-!
# `Aut` on column primitives: the program

`Aut⟨n, N, K, W, j, neg⟩` maps each of the `n` ring elements `a` of `ℤ_{2^K − 1}[X]/(X^N + 1)` to
`σ_{g^e}(a) = a(X^{g^e})`, `g = 1 + ⌊2N/W⌋`, `e = j` (`neg ≠ 1`) or `W − j` (`neg = 1`).

The program runs on 59 tapes. Tapes `0`–`5` hold the parameters, `6` the word `X` of the `n`
elements (`N` blocks of `K` bits each, coefficient `0` first); the result is left on tape `6`.

* `setUn`: `Un = 1^n`. With `N = 0` (`pN0`) the program only runs `n` rounds of one primitive.
* `setQ`: `Qw = 2N` and `ONEw = 1` in `|N| + 3` bits; `setE`: the bits `Ew` of `e`, of
  `|W| + |j| + 1` bits (`W − j` by a subtraction with a guard bit).
* `expo`: square-and-multiply over the bits of `Ew`, `Rw := Gw^e mod 2N`, with the modular
  multiplication `mulModN`; it runs once per element, so that its cost carries the factor `n`.
* With `K = 0` (`pK0`) the output is empty: `Gw := 1` and `n` rounds of `expo`.
* Otherwise (`pK1`): `Wk = 1^K`, `Uq = 1^N`, `V2 = 1^{2N}` (`setU`); `Gw = g mod 2N` (`setG`, by
  counting `2N` steps in blocks of `W` when `1 ≤ W ≤ 2^{|N|+1}`); `D = 1^d`, `d = g^e mod 2N`
  (`setD`); the zero words, the queue `Y` and the copy `Xs` of `X` (`setZ`); the mask of the first
  block (`setM`); the Mersenne registers (`setK`). Then `n` rounds of `body`: load the next
  element, Horner's rule `e_{j+1} = X^{−d}(e_j + a_j)` over its `N` coefficients (`hStepP`),
  `N` more multiplications by `X^{−d}` (`rotD`), the canonical pass, and the swap of the result
  into the queue. Finally the queue moves to tape `6`.

Every branch on a data tape has primitive branches with the same skeleton, so the time depends
only on the parameters (`obp_prog`).

Tapes: `7` rem, `8` ucnt, `9` utmp (`unaryB`); `10` Un, `11` Cn; `12` Qw, `13` ONEw, `14` Gw,
`15` Ew; `16` Rw, `17` Rc, `18` T1, `19` Gc, `20` mc, `21` mn; `22` Eb, `23` Ec; `24` Aw, `25` Bw,
`26` Tn, `27` Ca; `28` Lc, `29` Cq; `30` Wk, `31` Uq, `32` V2, `33` Wu, `34` Cd, `35` Cv; `36` D;
`37` Z0, `38` MASK, `39` Zd; `40` Xs, `41` Xe, `42` E, `43` A, `44` Y; `45` Dc, `46` Ch, `47` Cr,
`48` Ce, `49` Cw, `50` f; `51` P, `52` B, `53` Dr, `54` TOP, `55` LOW, `56` ONE; `57` rC, `58` rA.
-/

namespace SigabaNeo.Circuit.RingOps

namespace AutTM

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic SigabaNeo.ComponentMachines.Automorphism

/-! ### The blocks -/

/-- A primitive on a blank tape. -/
def skip : Prog 59 := .prim (.clear 26)

/-- `Un = 1^n`. -/
def setUn : Prog 59 := unaryB 0 7 8 10 9

/-- `N = 0`: `n` rounds of one primitive. -/
def pN0 : Prog 59 := .seq (cloop 11 10 skip) (.prim (.clear 10))

/-- `Qw = 2N`, `ONEw = 1`, in `|N| + 3` bits. -/
def setQ : Prog 59 :=
  seqs (.prim (.copy 12 1)) [.prim (.snoc 12 false), .prim (.cons 12 false), .prim (.cons 12 false),
    .prim (.copy 13 12), setZero 13, .prim (.tail 13), .prim (.snoc 13 true)]

/-- `Ew := Aw − Bw`, or `0` on a borrow. -/
def subE : Prog 59 :=
  seqs (sub 24 25) [.ifBit 24 (setZero 24) (.prim (.carry keepOp 24 24)), .prim (.copy 15 24)]

/-- The bits of `e`: `W − j` if `neg = 1`, else `j`, in `|W| + |j| + 1` bits. -/
def setE : Prog 59 :=
  seqs (.prim (.copy 24 3)) [.prim (.copy 25 4), cloop 27 4 (.prim (.cons 24 false)),
    cloop 27 3 (.prim (.cons 25 false)), .prim (.cons 24 false), .prim (.cons 25 false),
    .ifBlank 5 (.prim (.copy 15 25))
      (seqs (.prim (.copy 26 5)) [.prim (.tail 26), .ifBlank 26 subE (.prim (.copy 15 25))]),
    .prim (.clear 24), .prim (.clear 25), .prim (.clear 26)]

/-- One round of square-and-multiply. -/
def expBody : Prog 59 :=
  seqs (.prim (.copy 17 16)) [mulModN 18 16 17 12 20 21, .prim (.copy 16 18), .prim (.copy 19 14),
    mulModN 18 16 19 12 20 21, .ifBit 22 (.prim (.copy 16 18)) (.prim (.copy 16 16)),
    .prim (.tail 22), .prim (.clear 18)]

/-- `Rw := Gw^e mod Qw`. -/
def expo : Prog 59 := seqs (.prim (.copy 16 13)) [.prim (.copy 22 15), cloop 23 15 expBody]

/-- Every tape from `7` on cleared. -/
def clr7 : Prog 59 :=
  seqs (.prim (.clear 7)) [.prim (.clear 8), .prim (.clear 9), .prim (.clear 10), .prim (.clear 11), .prim (.clear 12), .prim (.clear 13), .prim (.clear 14), .prim (.clear 15), .prim (.clear 16), .prim (.clear 17), .prim (.clear 18), .prim (.clear 19), .prim (.clear 20), .prim (.clear 21), .prim (.clear 22), .prim (.clear 23), .prim (.clear 24), .prim (.clear 25), .prim (.clear 26), .prim (.clear 27), .prim (.clear 28), .prim (.clear 29), .prim (.clear 30), .prim (.clear 31), .prim (.clear 32), .prim (.clear 33), .prim (.clear 34), .prim (.clear 35), .prim (.clear 36), .prim (.clear 37), .prim (.clear 38), .prim (.clear 39), .prim (.clear 40), .prim (.clear 41), .prim (.clear 42), .prim (.clear 43), .prim (.clear 44), .prim (.clear 45), .prim (.clear 46), .prim (.clear 47), .prim (.clear 48), .prim (.clear 49), .prim (.clear 50), .prim (.clear 51), .prim (.clear 52), .prim (.clear 53), .prim (.clear 54), .prim (.clear 55), .prim (.clear 56), .prim (.clear 57), .prim (.clear 58)]

/-- `K = 0`: `n` rounds of `expo`. -/
def pK0 : Prog 59 := seqs (.prim (.copy 14 13)) [cloop 11 10 expo, clr7]

/-- `Wk = 1^K`, `Uq = 1^N`, `V2 = 1^{2N}`. -/
def setU : Prog 59 := seqs (unaryB 2 7 8 30 9) [unaryB 1 7 8 31 9, unaryB 12 7 8 32 9]

/-- One of the `2N` counting rounds: a block of `W` rounds adds `1` to `Gw`. -/
def divBody : Prog 59 :=
  .seq (.prim (.tail 34)) (.ifBlank 34 (.seq (.prim (.copy 34 33)) (add 14 13)) (.seq skip skip))

/-- `Gw := 1 + ⌊2N/W⌋` for `W = |Wu| ≥ 1`. -/
def divG : Prog 59 :=
  seqs (unaryB 3 7 8 33 9) [.prim (.copy 34 33), cloop 35 32 divBody, .prim (.clear 33),
    .prim (.clear 34)]

/-- `Gw = g mod 2N`: the counting when `1 ≤ W` and `|W| ≤ |N| + 1`, else `g = 1`. -/
def setG : Prog 59 :=
  seqs (.prim (.copy 14 13)) [.ifBlank 3 skip (seqs (.prim (.copy 28 3)) [cloop 29 1 (.prim (.tail 28)),
    .prim (.tail 28), .ifBlank 28 divG skip, .prim (.clear 28)]), condSub 14 12 20]

/-- `D = 1^d`. -/
def setD : Prog 59 := unaryB 16 7 8 36 9

/-- `D := D ++ b^(|S| |B|)` through the blank counter `C`, with `A` a copy of `S`. -/
def crep (A S B C D : Fin 59) (b : Bool) : Prog 59 := .seq (.prim (.copy A S)) (rep A B C D b)

/-- The zero words, the queue and the copy of `X`. -/
def setZ : Prog 59 :=
  seqs (crep 58 31 30 57 37 false) [.prim (.copy 41 37), .prim (.copy 42 37), .prim (.copy 39 37),
    .prim (.copy 40 6), .prim (.copy 44 6), setZero 44]

/-- The mask `1^K 0^{(N − 1) K}`. -/
def setM : Prog 59 := .seq (.prim (.copy 38 37)) (.prim (.carry orA 38 30))

/-- The Mersenne registers. -/
def setK : Prog 59 :=
  seqs (.prim (.copy 55 30)) [.prim (.cons 55 false), .prim (.copy 54 55), setZero 54,
    .prim (.tail 54), .prim (.cons 54 true), .prim (.copy 56 55), setZero 56, .prim (.tail 56),
    .prim (.snoc 56 true), .prim (.copy 51 55), setZero 51, .prim (.copy 52 51),
    .prim (.copy 53 51)]

/-- `E := X^{−d} E` (`d = |D|`). -/
abbrev rotE : Prog 59 := rotD 49 30 32 45 36 42 39 47

/-- One Horner round: add the first block of `Xe` to `E`, rotate `Xe`, multiply `E` by `X^{−d}`. -/
def hStepP : Prog 59 :=
  seqs (.prim (.copy 43 41)) [.prim (.carry andOp 43 38),
    elemLoop 48 31 49 30 42 43 51 52 53 50 (maddB 51 52 53 54 55), .prim (.clear 43), rotB 49 30 41,
    rotE]

/-- One element. -/
def body : Prog 59 :=
  seqs expo [loadG 49 37 41 40, cloop 46 31 hStepP, cloop 46 31 rotE,
    elemLoop 48 31 49 30 42 39 51 52 53 50 (canonB 51 53 56), swapG 49 37 44 42 50,
    .prim (.copy 41 37)]

/-- The result to tape `6`, every tape from `7` on cleared. -/
def fin : Prog 59 := .seq (.prim (.copy 6 44)) clr7

/-- `K > 0`. -/
def pK1 : Prog 59 := seqs setU [setG, expo, setD, setZ, setM, setK, cloop 11 10 body, fin]

/-- `N > 0`. -/
def pMain : Prog 59 := seqs setQ [setE, .ifBlank 2 pK0 pK1]

/-- The program. -/
def prog : Prog 59 := .seq setUn (.ifBlank 1 pN0 pMain)

/-! ### Well-formedness and obliviousness -/

theorem wf_prog : prog.WF := wf_of_wfB (by decide)
theorem coinFree_prog : prog.CoinFree := rfl

/-- The tapes whose words depend on the input. -/
def dataT : Finset (Fin 59) := {6, 40, 41, 42, 43, 44, 50, 51, 52, 53}

/-- The public tapes: all others. -/
def pubP : Finset (Fin 59) := Finset.univ \ dataT

/-- A bit branch on any tape with primitive branches of one skeleton writing data tapes. -/
theorem obp_ifBit_prims {k : ℕ} {P : Finset (Fin k)} {i : Fin k} {p q : Prim k}
    (hp : primAgree P p) (hq : primAgree P q) (hs : (Prog.prim p).skel = (Prog.prim q).skel)
    (hwp : ∀ t ∈ P, (Prog.prim p).preservesB t = true)
    (hwq : ∀ t ∈ P, (Prog.prim q).preservesB t = true) :
    ObP P (.ifBit i (.prim p) (.prim q)) :=
  .ifBitX i (.prim' hp) (.prim' hq) (crossOK_of_obl (Obl.prim p) (Obl.prim q) hs rfl rfl
    (fun t ht => preserves_of_preservesB (hwp t ht)) fun t ht => preserves_of_preservesB (hwq t ht))

/-- `ObP` for a program whose bit branches are on public tapes or have primitive branches. -/
macro "obp2_tac" : tactic => `(tactic| (repeat' first
  | exact ObP.prim' (by decide)
  | apply ObP.seq
  | apply ObP.loop
  | apply ObP.ifBlank
  | (apply ObP.ifBitP _ (by decide))
  | exact obp_ifBit_prims (by decide) (by decide) rfl (by decide) (by decide)))

theorem obp_prog : ObP pubP prog := by
  simp only [prog, setUn, unaryB, unaryBody, pN0, cloop, skip, pMain, setQ, seqs, setZero, setE,
    subE, sub, add, pK0, expo, expBody, mulModN, hornerN, condSub, sin, clr7, pK1, setU, setG, divG,
    divBody, setD, crep, rep, fill, setZ, setM, setK, rotE, rotD, rotDBody, rotB, negRot, npush,
    push, hStepP, elemLoop, elemBody, swapG, swapStep, takeHead, loadG, loadStep, maddB, maddRest,
    canonB, body, fin]
  obp2_tac

theorem paramOrBlank_pubP : ∀ i ∈ pubP, ParamOrBlank Aut i.val := by
  intro i hi
  simp only [ParamOrBlank, show Aut.params.length = 6 from rfl, show Aut.inputs.length = 1 from rfl]
  have : i ≠ 6 := fun h => by subst h; simp [pubP, dataT] at hi
  have : i.val ≠ 6 := fun h => this (Fin.ext h)
  omega

end AutTM

end SigabaNeo.Circuit.RingOps
