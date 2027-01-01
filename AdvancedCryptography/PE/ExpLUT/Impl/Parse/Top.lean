import SigabaNeoStd.Machines.ComponentMachine.RingParser.Map
import PE.ExpLUT.Impl.Parse.DimsProg
import SigabaNeoStd.Machines.ComponentMachine.RingParser.Cells
import SigabaNeoStd.Machines.ComponentMachine.RingParser.Pass1
import SigabaNeoStd.Machines.ComponentMachine.RingParser.Pass2
import SigabaNeoStd.Machines.ComponentMachine.RingParser.Out

/-!
# The whole parsing machine

`ParseTM.prog : Prog 56` composes the blocks of this directory along injective relabellings:

| tapes | role |
| --- | --- |
| 0–7 | the parameters `S, k, Nx, W, nb, nh, N, Kp` (binary) |
| 8, 9 | the input bits `x` and the length `xl` (`W` bits, big-endian) |
| 10–15 | `1^N`, `1^K`, `1^R`, `1^(mb+K)`, `1^(2b)`, `1^Kp` |
| 16 | the cell word |
| 17, 18 | the read pass: row-0 registers and values |
| 19, 20, 21 | the check pass: coefficients, values, verdict |
| 22 | the ballast `1^(R N (K + Kp))`, which keeps every later sweep long |
| 23 | scratch for the ballast |
| 24–29 | the six port words |
| 30–55 | scratch of the blocks |

The phases: the dimensions (`DimsTM.dimsP`, which branches on the parameter bits only), the
ballast, the cells (`CellsTM.cellsP`), the read pass (`pass1`), the check pass (`pass2`), the
output phase (`OutTM.blk`), and the final moves of the ports onto tapes `0–5`.
-/

namespace SigabaNeo.ComponentMachines.ExpLUTParse

open SigabaNeo.ComponentMachines.RingParser

open SigabaNeo.Tape SigabaNeo.Tape.Prog

namespace ParseTM

/-- The tapes of the dims block. -/
def uD : Fin 16 → Fin 56 := ![0, 1, 7, 10, 11, 12, 13, 14, 15, 30, 31, 32, 33, 34, 35, 36]

/-- The tapes of the cell block. -/
def uC : Fin 9 → Fin 56 := ![8, 9, 16, 30, 31, 32, 33, 34, 35]

/-- The tapes of the read pass. -/
def u1 : Fin 16 → Fin 56 := ![16, 12, 10, 11, 17, 18, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]

/-- The tapes of the check pass. -/
def u2 : Fin 35 → Fin 56 := ![16, 12, 10, 11, 17, 18, 19, 20, 21, 30, 31, 32, 33, 34, 35, 36,
  37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55]

/-- The tapes of the output phase. -/
def uO : Fin 27 → Fin 56 := ![24, 25, 26, 27, 28, 29, 19, 20, 21, 10, 11, 15, 13, 14, 12, 30,
  31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41]

theorem uD_inj : Function.Injective uD := by decide
theorem uC_inj : Function.Injective uC := by decide
theorem u1_inj : Function.Injective u1 := by decide
theorem u2_inj : Function.Injective u2 := by decide
theorem uO_inj : Function.Injective uO := by decide

/-- The dimensions, after a first primitive that charges for the initial words. -/
def dimsPh : Prog 56 := map uD (.seq (.prim (.copy 0 0)) DimsTM.dimsP)

/-- The ballast `1^(R N (K + Kp))` on tape 22 (scratch 23, counters 30, 31). -/
def ballast : Prog 56 :=
  seqs (mulU 12 10 23 30 31) [mulU 23 11 22 30 31, mulU 23 15 22 30 31, .prim (.clear 23)]

/-- The clears of the tapes `i, i + 1, …, i + n − 1`. -/
def clears (i : ℕ) : ℕ → Prog 56
  | 0 => .prim (.copy 0 0)
  | n + 1 => .seq (clears i n) (.prim (.clear (Fin.ofNat 56 (i + n))))

/-- The ports `24 + j` moved to the tapes `j < n`. -/
def moves : ℕ → Prog 56
  | 0 => .prim (.copy 0 0)
  | n + 1 => .seq (moves n) (.prim (.copy (Fin.ofNat 56 n) (Fin.ofNat 56 (24 + n))))

/-- The final moves: all tapes below 24 cleared, the ports moved down, their old tapes cleared. -/
def finP : Prog 56 := seqs (clears 0 24) [moves 6, clears 24 6]

/-- Everything after the dimensions. -/
def rest : Prog 56 :=
  seqs ballast [map uC CellsTM.cellsP, map u1 pass1, map u2 pass2, map uO OutTM.blk, finP]

/-- **The parsing machine.** -/
def prog : Prog 56 := .seq dimsPh rest

/-! ### Syntactic facts -/

theorem wf_clears (i : ℕ) : ∀ n, (clears i n).WF
  | 0 => trivial
  | n + 1 => ⟨wf_clears i n, trivial⟩

theorem wf_moves : ∀ n, (moves n).WF
  | 0 => trivial
  | n + 1 => ⟨wf_moves n, trivial⟩

theorem coinFree_clears (i : ℕ) : ∀ n, (clears i n).CoinFree
  | 0 => rfl
  | n + 1 => by
    simp only [CoinFree, clears, coinFreeB, Bool.and_true]; exact coinFree_clears i n

theorem coinFree_moves : ∀ n, (moves n).CoinFree
  | 0 => rfl
  | n + 1 => by simp only [CoinFree, moves, coinFreeB, Bool.and_true]; exact coinFree_moves n

theorem obl_clears (i : ℕ) : ∀ n, (clears i n).Obl
  | 0 => .prim _
  | n + 1 => .seq (obl_clears i n) (.prim _)

theorem obl_moves : ∀ n, (moves n).Obl
  | 0 => .prim _
  | n + 1 => .seq (obl_moves n) (.prim _)

theorem wf_finP : finP.WF := ⟨wf_clears 0 24, wf_moves 6, wf_clears 24 6⟩

theorem coinFree_finP : finP.CoinFree := by
  simp only [CoinFree, finP, seqs, coinFreeB, Bool.and_eq_true]
  exact ⟨coinFree_clears 0 24, coinFree_moves 6, coinFree_clears 24 6⟩

theorem obl_finP : finP.Obl := .seq (obl_clears 0 24) (.seq (obl_moves 6) (obl_clears 24 6))

theorem wf_ballast : ballast.WF :=
  ⟨wf_mulU (by decide) (by decide) (by decide), wf_mulU (by decide) (by decide) (by decide),
    wf_mulU (by decide) (by decide) (by decide), trivial⟩

theorem coinFree_ballast : ballast.CoinFree := rfl

theorem obl_ballast : ballast.Obl := .seq obl_mulU (.seq obl_mulU (.seq obl_mulU (.prim _)))

theorem coinFree_dimsP' : (Prog.seq (.prim (.copy 0 0)) DimsTM.dimsP).CoinFree := by
  simp only [CoinFree, coinFreeB, Bool.true_and]; exact DimsTM.coinFree_dimsP

theorem wf_dimsPh : dimsPh.WF := WF.map uD_inj ⟨trivial, DimsTM.wf_dimsP⟩
theorem coinFree_dimsPh : dimsPh.CoinFree := coinFree_map uD coinFree_dimsP'

theorem wf_rest : rest.WF :=
  ⟨wf_ballast, WF.map uC_inj CellsTM.wf_cellsP, WF.map u1_inj wf_pass1, WF.map u2_inj wf_pass2,
    WF.map uO_inj OutTM.wf_blk, wf_finP⟩

theorem coinFree_rest : rest.CoinFree := by
  simp only [CoinFree, rest, seqs, coinFreeB, Bool.and_eq_true]
  exact ⟨coinFree_ballast, coinFree_map uC CellsTM.coinFree_cellsP, coinFree_map u1 coinFree_pass1,
    coinFree_map u2 coinFree_pass2, coinFree_map uO OutTM.coinFree_blk, coinFree_finP⟩

theorem obl_rest : rest.Obl :=
  .seq obl_ballast (.seq (obl_map uC CellsTM.obl_cellsP) (.seq (obl_map u1 obl_pass1)
    (.seq (obl_map u2 obl_pass2) (.seq (obl_map uO OutTM.obl_blk) obl_finP))))

theorem wf : prog.WF := ⟨wf_dimsPh, wf_rest⟩

theorem coinFree : prog.CoinFree := by
  simp only [CoinFree, prog, coinFreeB, Bool.and_eq_true]
  exact ⟨coinFree_dimsPh, coinFree_rest⟩

theorem charges : prog.charges = true := rfl

/-- The public tapes: all but the two input tapes. -/
def PP : Finset (Fin 56) := Finset.univ.erase 8 |>.erase 9

theorem uD_mem (m : Fin 16) : uD m ∈ PP := by revert m; decide

theorem obp_dimsPh : ObP PP dimsPh := obp_map_sub uD_inj uD_mem _ coinFree_dimsP'

end ParseTM

end SigabaNeo.ComponentMachines.ExpLUTParse
