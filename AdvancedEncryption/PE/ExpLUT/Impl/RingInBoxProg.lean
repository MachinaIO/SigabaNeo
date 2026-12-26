import PE.ExpLUT.Impl.RingInBoxMath
import SigabaNeoStd.Machines.IRMachine.ExpLUTRing.Gate
import SigabaNeoStd.Machines.IRMachine.ExpLUTArith.Rep
import SigabaNeoStd.Machines.IRMachine.ExpLUTSamp.Blocks
import SigabaNeoStd.Machines.Prog.RegMacros

/-!
# The `InBox` program

Twenty-two tapes: `0`–`4` the parameters `n`, `N`, `K`, `B`, `C` in binary, `5` the word `X` of
the `n N` coefficients of `K` bits, then scratch. The program (for `n, N ≥ 1`):

* `units`: `UK = 1^K` (tape `9`), `UB = 1^B` (`10`), `UC = 1^C` (`11`), `UN = 1^N` (`13`) and the
  counter `1^{n N}` (`14`), by `unaryB` and `rep`;
* `thr`: the threshold word `tw B C K` on tape `18`, one bit per round of a loop of `K` rounds,
  from the unary words `1^{B−1−C}` (`15`), `1^{B−1−p}` (`16`), `1^{C+1−p}` (`17`) by tests for
  blank words (all on words determined by the parameters);
* `init`: the queue `Xw := X` (`19`), the register `r := 1^K` (`20`), the flag `acc := [true]`
  (`21`);
* `partB`: `n N` rounds of `cbody`: load the next coefficient into `r` (one `carry` with
  `takeOp'`) and drop it from the queue (`K` rounds), complement it if its first bit is set
  (`absW`), compare the threshold word with it (`ltOp`), clear the flag on failure, and run two
  idle loops of `B` and `C` rounds (so that every round takes `Θ(K + B + C)` primitives); every
  primitive of `partB` keeps the word lengths and its only bit branch is between two primitives of
  the same skeleton, so it is oblivious;
* `finC`: the flag to tape `0`, every other tape cleared.
-/

namespace AdvancedEncryption.ExpLUT.Arch

open SigabaNeo SigabaNeo.Graph SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.IRMachines
open SigabaNeo.Examples.Regev.LogicTM SigabaNeo.IRMachines.ExpLUTRing
open SigabaNeo.IRMachines.ExpLUTBox SigabaNeo.IRMachines.ExpLUTWords Cslib Turing

namespace InBoxTM

/-- `n` ones. -/
abbrev ones (n : ℕ) : List Bool := List.replicate n true

/-! ### The program -/

def units : Prog 22 :=
  .seq (unaryB 2 6 7 9 8) (.seq (unaryB 3 6 7 10 8) (.seq (unaryB 4 6 7 11 8)
    (.seq (unaryB 0 6 7 12 8) (.seq (unaryB 1 6 7 13 8) (ExpLUTArith.rep 12 13 7 14 true)))))

/-- Bit `p` of the threshold when `p ≥ C + 1` fails: `p ≠ C` iff `|17| ≠ 1`. -/
def teq : Prog 22 :=
  .seq (.prim (.copy 8 17)) (.seq (.prim (.tail 8))
    (.seq (.ifBlank 8 (.prim (.cons 18 false)) (.prim (.cons 18 true))) (.prim (.clear 8))))

def tsel : Prog 22 :=
  .ifBlank 15 (.prim (.cons 18 false)) (.ifBlank 16 (.prim (.cons 18 false))
    (.ifBlank 17 (.prim (.cons 18 true)) teq))

def tbody : Prog 22 := .seq tsel (.seq (.prim (.tail 16)) (.prim (.tail 17)))

def thrPre : Prog 22 :=
  .seq (.prim (.copy 16 10)) (.seq (.prim (.tail 16)) (.seq (.prim (.copy 17 11))
    (.seq (.prim (.snoc 17 true)) (.seq (.prim (.copy 15 16)) (.seq (.prim (.copy 8 11))
      (.seq (.loop 8 (.prim (.tail 15))) (.prim (.copy 7 9))))))))

def thrPost : Prog 22 := .seq (.prim (.clear 15)) (.seq (.prim (.clear 16)) (.prim (.clear 17)))

def thr : Prog 22 := .seq thrPre (.seq (.loop 7 tbody) thrPost)

def init : Prog 22 := .seq (.prim (.copy 19 5)) (.seq (.prim (.copy 20 9)) (.prim (.cons 21 true)))

def partA : Prog 22 := .seq units (.seq thr init)

/-- The comparison part of a round. -/
def cmpP : Prog 22 :=
  .seq (condCarry 20 20 20 notOp keepOp) (.seq (.prim (.copy 15 18))
    (.seq (.prim (.carry ltOp 15 20)) (.prim (.carry ExpLUTWords.andNotOp 21 15))))

/-- The idle part of a round. -/
def idleP : Prog 22 :=
  .seq (.prim (.copy 16 10)) (.seq (.loop 16 (.prim (.clear 15))) (.seq (.prim (.copy 16 11))
    (.seq (.loop 16 (.prim (.clear 15))) (.seq (.prim (.clear 15)) (.prim (.copy 20 9))))))

def cbody : Prog 22 :=
  .seq (.prim (.carry takeOp' 20 19)) (.seq (.prim (.copy 16 9)) (.seq (.loop 16 (.prim (.tail 19)))
    (.seq cmpP idleP)))

def partB : Prog 22 := .seq (.prim (.copy 17 14)) (.loop 17 cbody)

def finC : Prog 22 :=
  line (.copy 0 21) [.clear 1, .clear 2, .clear 3, .clear 4, .clear 5, .clear 6, .clear 7, .clear 8,
    .clear 9, .clear 10, .clear 11, .clear 12, .clear 13, .clear 14, .clear 15, .clear 16,
    .clear 17, .clear 18, .clear 19, .clear 20, .clear 21]

def pAB : Prog 22 := .seq partA partB

def prog : Prog 22 := .seq pAB finC

theorem wf : prog.WF := wf_of_wfB (by decide)

theorem coinFree : prog.CoinFree := rfl

/-- The public tapes: the parameters and the scratch tape `6` of `unaryB`. -/
def P : Finset (Fin 22) := {0, 1, 2, 3, 4, 6}

theorem obp_units : ObP P units := by
  unfold units
  refine .seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide))
    (.seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide))
      (.seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide))
        (.seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide))
          (.seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide)) ?_))))
  unfold ExpLUTArith.rep ExpLUTArith.fill
  obp_tac

theorem obl_partB : partB.Obl := by
  unfold partB cbody cmpP idleP
  oblTac

theorem obp_pAB : ObP P pAB := by
  refine .seq (.seq obp_units ?_) (ObP.of_obl obl_partB rfl ?_)
  · unfold thr thrPre thrPost tbody tsel teq init
    obp_tac
  · intro t ht
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact preserves_of_preservesB (by decide)

theorem obp_finC : ObP ∅ finC := obp_line _ _

end InBoxTM

end AdvancedEncryption.ExpLUT.Arch
