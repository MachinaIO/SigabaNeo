import SigabaNeoStd.Circuit.RingOps.Impl.RingMonoMulMath
import SigabaNeoStd.Machines.ComponentMachine.Monomial.MulMod
import SigabaNeoStd.Machines.ComponentMachine.BranchGate
import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.Rep
import SigabaNeoStd.Machines.ComponentMachine.Sampler.Blocks
import SigabaNeoStd.Machines.Prog.RegMacros
import SigabaNeoStd.Circuit.Ops.Logic

/-!
# The `MonoMul` program

Twenty-eight tapes: `0`–`3` the parameters `N`, `K`, `E`, `m` in binary, `4` the input `x` of `E`
bits, then scratch. The program (for `N ≥ 1`), with words of `W = |N| + 2` bits for the residues
modulo `2N`:

* `units`: `1^N` (tapes `26`, the round counter, and `27`), `1^K` (`9`) and `1^{N K}` (`10`), by
  `unaryB` and `rep`;
* `regs`: the modulus `2N` (`11`), the word `1` (`12`), the flag `[K ≥ 2]` (`13`), and the
  counters `i = 0` (`14`) and `i + N = N` (`15`);
* `rounds`: `N` rounds of `rbody`, one per coefficient `i`: `T := m mod 2N` and
  `t := T x mod 2N` by two Horner multiplications (`mulModX`, oblivious), the flags `[t = i]` and
  `[t = i + N]` by `eq`, then the word `cw K [t = i] [t = i + N]` appended to the output (`25`),
  and the counters incremented. Every primitive keeps the word lengths independent of `x`, so
  the rounds are oblivious;
* `fin`: the output to tape `0`, every other tape cleared.

The rounds recompute `T` and `t`, so that every round takes `Θ(|m| + E + K + 1)` primitives.
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Circuit.Ops.LogicTM SigabaNeo.ComponentMachines.BranchGate
open SigabaNeo.ComponentMachines.Monomial SigabaNeo.ComponentMachines.Words Cslib Turing

namespace MonoMulTM

/-- `n` ones. -/
abbrev ones (n : ℕ) : List Bool := List.replicate n true

/-! ### The program -/

def units : Prog 28 :=
  .seq (unaryB 0 5 6 8 7) (.seq (unaryB 1 5 6 9 7) (.seq (.prim (.copy 26 8))
    (.seq (.prim (.copy 27 8)) (RingArithmetic.rep 8 9 6 10 true))))

/-- The modulus `2N` and the word `1`. -/
def rQ : Prog 28 :=
  seqs (.prim (.copy 11 0)) [.prim (.snoc 11 false), .prim (.cons 11 false),
    .prim (.copy 12 11), .prim (.carry oneOp 12 12)]

/-- The flag `[K ≥ 2]`. -/
def rG : Prog 28 :=
  seqs (.prim (.copy 7 9)) [.prim (.tail 7),
    .ifBlank 7 (.prim (.cons 13 false)) (.prim (.cons 13 true)), .prim (.clear 7)]

/-- The counters `0` and `N`. -/
def rC : Prog 28 :=
  seqs (.prim (.copy 14 12)) [.prim (.carry subBit 14 12), .prim (.copy 15 0),
    .prim (.cons 15 false), .prim (.cons 15 false)]

def regs : Prog 28 := .seq rQ (.seq rG rC)

/-- The word of one coefficient, from the flags `22` (`[t = i]`) and `23` (`[t = i + N]`). -/
def wr : Prog 28 :=
  seqs (.prim (.carry Words.andOp 22 13)) [.prim (.copy 24 9), .prim (.tail 24),
    .loop 24 (.prim (.snocHead 25 23)), .ifBlank 9 (.prim (.clear 24)) (.prim (.snocHead 25 22))]

/-- `T := m mod 2N` (`16`) and `t := T x mod 2N` (`17`). -/
def mulP : Prog 28 :=
  seqs (.prim (.copy 18 3)) [mulModX 16 12 18 11 20 21, .prim (.copy 19 4),
    mulModX 17 16 19 11 20 21]

/-- The flags `[t = i]` (`22`) and `[t = i + N]` (`23`). -/
def cmpP : Prog 28 := .seq (.prim (.eq 17 14 22)) (.prim (.eq 17 15 23))

/-- The counters incremented, the scratch tapes cleared. -/
def incP : Prog 28 :=
  seqs (.prim (.carry addBit 14 12)) [.prim (.carry addBit 15 12), .prim (.clear 16),
    .prim (.clear 17), .prim (.clear 22), .prim (.clear 23)]

def rbody : Prog 28 := .seq mulP (.seq cmpP (.seq wr incP))

def rounds : Prog 28 := .loop 26 rbody

def fin : Prog 28 :=
  line (.copy 0 25) [.clear 1, .clear 2, .clear 3, .clear 4, .clear 5, .clear 6, .clear 7, .clear 8,
    .clear 9, .clear 10, .clear 11, .clear 12, .clear 13, .clear 14, .clear 15, .clear 16,
    .clear 17, .clear 18, .clear 19, .clear 20, .clear 21, .clear 22, .clear 23, .clear 24,
    .clear 25, .clear 26, .clear 27]

def setup : Prog 28 := .seq units regs

def pAB : Prog 28 := .seq setup rounds

def prog : Prog 28 := .seq pAB fin

theorem wf : prog.WF := wf_of_wfB (by decide)

theorem coinFree : prog.CoinFree := rfl

/-- The public tapes: the parameters and the scratch tape `5` of `unaryB`. -/
def P : Finset (Fin 28) := {0, 1, 2, 3, 5}

theorem obp_setup : ObP P setup := by
  refine .seq ?_ ?_
  · unfold units
    refine .seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide))
      (.seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide)) ?_)
    unfold RingArithmetic.rep RingArithmetic.fill
    obp_tac
  · unfold regs rQ rG rC seqs
    obp_tac

theorem obl_rounds : rounds.Obl := by
  unfold rounds rbody mulP cmpP wr incP seqs
  refine Obl.loop _ ?_
  repeat' first
    | exact Obl.prim _
    | exact obl_mulModX _ _ _ _ _ _
    | apply Obl.seq
    | apply Obl.loop
    | apply Obl.ifBlank

theorem obp_pAB : ObP P pAB := by
  refine .seq obp_setup (ObP.of_obl obl_rounds rfl ?_)
  intro t ht
  simp only [P, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact preserves_of_preservesB (by decide)

theorem obp_fin : ObP ∅ fin := obp_line _ _

end MonoMulTM

end SigabaNeo.Circuit.RingOps
