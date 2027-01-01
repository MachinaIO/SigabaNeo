import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionOperands
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionMulWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionRound

/-!
# Instructions 621 to 701 of decision_first_kernel

The eight words of `x` in the comparison registers are multiplied by `2 R`, where register
573 holds `R`. The nine product words, the carry above the eighth word and seven copies of
input words reach instruction 702 together with the inputs that later instructions read.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4200000
set_option exponentiation.threshold 512

variable {radix width : ℕ}
variable {T : Type} {P : Machine T} {t : T} {W : WriteSet} {M N : Mem} {s : Thread}
    {acc : ℕ} {r a b : UInt64} {R x : ℕ}

/-- Registers on arrival at instruction 621. -/
def mulStart (R x : ℕ) (acc : ℕ) (a b : UInt64) : SymRegs := (573,u R)::mulKeep x acc a b

/-- Registers on arrival at instruction 702. -/
def mulProduct (R x : ℕ) (acc : ℕ) (a b : UInt64) : SymRegs :=
  product (x * (2*R)) <|
    widened x ++ mulKeep x acc a b

/-- The two halves of the doubled factor above the kept registers. -/
def mulBase (r : UInt64) (x : ℕ) (acc : ℕ) (a b : UInt64) : SymRegs :=
  (577,low32 (u (Fixed.word x 0)))::(576,mulLow r)::(581,mulHigh r)::mulKeep x acc a b

/-- The narrowed input word and the output word of every row up to row `k`. -/
def mulOuts (r : UInt64) (x : ℕ) : ℕ → SymRegs
  | 0 => [(579,mulOut r x 0)]
  | k+1 => (575+10*(k+1),low32 (u (Fixed.word x (k+1))))::(579+10*(k+1),mulOut r x (k+1))::
      mulOuts r x k

/-- Registers after row `k`, with its carry and the upper half of that carry. -/
def mulStage (r : UInt64) (x : ℕ) (acc : ℕ) (a b : UInt64) (k : ℕ) : SymRegs :=
  (583+10*k,mulCarry r x k)::(584+10*k,shrw 64 (mulCarry r x k) 32)::
    (mulOuts r x k ++ mulBase r x acc a b)

/-- Registers after the last row. -/
def mulDone (r : UInt64) (x : ℕ) (acc : ℕ) (a b : UInt64) : SymRegs :=
  (654,low32 (mulCarry r x 7))::(653,mulCarry r x 7)::(mulOuts r x 7 ++ mulBase r x acc a b)

/-- Closes a straight-line interval whose final registers agree by computation. -/
local macro "pure_rfl" : tactic =>
  `(tactic| (refine ⟨rfl,fun _ _ _ _ => ?_⟩; repeat first | exact trivial | refine ⟨rfl,?_⟩))

theorem mulRow0 : Pure (kernel radix width).body 621 11 ((573,r)::mulKeep x acc a b)
    (mulStage r x acc a b 0) := by pure_rfl

theorem mulRow1 : Pure (kernel radix width).body 632 10 (mulStage r x acc a b 0)
    (mulStage r x acc a b 1) := by pure_rfl

theorem mulRow2 : Pure (kernel radix width).body 642 10 (mulStage r x acc a b 1)
    (mulStage r x acc a b 2) := by pure_rfl

theorem mulRow3 : Pure (kernel radix width).body 652 10 (mulStage r x acc a b 2)
    (mulStage r x acc a b 3) := by pure_rfl

theorem mulRow4 : Pure (kernel radix width).body 662 10 (mulStage r x acc a b 3)
    (mulStage r x acc a b 4) := by pure_rfl

theorem mulRow5 : Pure (kernel radix width).body 672 10 (mulStage r x acc a b 4)
    (mulStage r x acc a b 5) := by pure_rfl

theorem mulRow6 : Pure (kernel radix width).body 682 10 (mulStage r x acc a b 5)
    (mulStage r x acc a b 6) := by pure_rfl

theorem mulRow7 : Pure (kernel radix width).body 692 10 (mulStage r x acc a b 6)
    (mulDone r x acc a b) := by pure_rfl

theorem mulProduct_live (hR : R ≤ 2^35) (hx : x < 2^230) :
    Live (mulDone (u R) x acc a b) (mulProduct R x acc a b) :=
  have lt : x < 2^256 := by omega
  ⟨congrArg some (mulTop_eq hR lt),congrArg some (mulCarry_last hR lt),
    congrArg some (mulOut_eq hR 7),congrArg some (mulOut_eq hR 6),
    congrArg some (mulOut_eq hR 5),congrArg some (mulOut_eq hR 4),
    congrArg some (mulOut_eq hR 3),congrArg some (mulOut_eq hR 2),
    congrArg some (mulOut_eq hR 1),congrArg some (mulOut_eq hR 0),
    rfl,rfl,rfl,rfl,congrArg some (low32_word x 4),congrArg some (low32_word x 5),
    congrArg some (low32_word x 6),by live⟩

/-- Instructions 621 to 701 leave the nine words of `x * (2 R)` and the carry above the
eighth word, and keep the sum, the operand and both stack pointers. -/
theorem mulRun (hc : (P.env t).code = (kernel radix width).body)
    (hw : (P.env t).window = 0) (hR : R ≤ 2^35) (hx : x < 2^230)
    (hs : Abs s 621 (mulStart R x acc a b)) :
    ∃ z, Lane P t W M N s z blank ∧ Abs z 702 (mulProduct R x acc a b) := by
  have h : Reach P t W M N s 621 _ := ⟨s,Lane.nil s,hs⟩
  have h := h.run hc hw mulRow0
  have h := h.run hc hw mulRow1
  have h := h.run hc hw mulRow2
  have h := h.run hc hw mulRow3
  have h := h.run hc hw mulRow4
  have h := h.run hc hw mulRow5
  have h := h.run hc hw mulRow6
  have h := h.run hc hw mulRow7
  obtain ⟨z,l,hz⟩ := h
  exact ⟨z,l,hz.sub (Live.sub (mulProduct_live hR hx))⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
