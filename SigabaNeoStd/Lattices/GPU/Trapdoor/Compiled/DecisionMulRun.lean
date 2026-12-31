import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionMulWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionRound

/-!
# Instructions 310 to 390 of decision_first_kernel

The eight words of `x` in registers 232 down to 225 are multiplied by `2 R`, where register
291 holds `R`. The nine product words, the carry above the eighth word and three copies of
input words reach instruction 391 together with the inputs that later instructions read.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 512

variable {T : Type} {P : Machine T} {t : T} {W : WriteSet} {M N : Mem} {s : Thread}
    {r p q e a b : UInt64} {R x : ℕ}

/-- The words of `x` and the registers that the multiplication passes through unchanged. -/
def mulKeep (x : ℕ) (p q e a b : UInt64) : SymRegs :=
  [(232,u (Fixed.word x 0)),(231,u (Fixed.word x 1)),(230,u (Fixed.word x 2)),
    (229,u (Fixed.word x 3)),(228,u (Fixed.word x 4)),(227,u (Fixed.word x 5)),
    (226,u (Fixed.word x 6)),(225,u (Fixed.word x 7)),(234,p),(233,q),(224,e),(6,a),(7,b)]

/-- Registers on arrival at instruction 310. Register `232-k` holds word `k` of `x`. -/
def mulStart (R x : ℕ) (p q e a b : UInt64) : SymRegs := (291,u R)::mulKeep x p q e a b

/-- Registers on arrival at instruction 391. -/
def mulProduct (R x : ℕ) (p q e a b : UInt64) : SymRegs :=
  product (x * (2*R)) <|
    (333,u (Fixed.word x 4))::(343,u (Fixed.word x 5))::(353,u (Fixed.word x 6))::
    mulKeep x p q e a b

/-- The two halves of the doubled factor above the kept registers. -/
def mulBase (r : UInt64) (x : ℕ) (p q e a b : UInt64) : SymRegs :=
  (294,mulLow r)::(299,mulHigh r)::mulKeep x p q e a b

/-- The narrowed input word and the output word of every row up to row `k`. -/
def mulOuts (r : UInt64) (x : ℕ) : ℕ → SymRegs
  | 0 => [(297,mulOut r x 0)]
  | k+1 => (293+10*(k+1),low32 (u (Fixed.word x (k+1))))::(297+10*(k+1),mulOut r x (k+1))::
      mulOuts r x k

/-- Registers after row `k`, with its carry and the upper half of that carry. -/
def mulStage (r : UInt64) (x : ℕ) (p q e a b : UInt64) (k : ℕ) : SymRegs :=
  (301+10*k,mulCarry r x k)::(302+10*k,shrw 64 (mulCarry r x k) 32)::
    (mulOuts r x k ++ mulBase r x p q e a b)

/-- Registers after the last row. -/
def mulDone (r : UInt64) (x : ℕ) (p q e a b : UInt64) : SymRegs :=
  (372,low32 (mulCarry r x 7))::(371,mulCarry r x 7)::(mulOuts r x 7 ++ mulBase r x p q e a b)

/-- Closes a straight-line interval whose final registers agree by computation. -/
local macro "pure_rfl" : tactic =>
  `(tactic| (refine ⟨rfl,fun _ _ _ _ => ?_⟩; repeat first | exact trivial | refine ⟨rfl,?_⟩))

theorem mulRow0 : Pure decision_first_kernel.body 310 11 ((291,r)::mulKeep x p q e a b)
    (mulStage r x p q e a b 0) := by pure_rfl

theorem mulRow1 : Pure decision_first_kernel.body 321 10 (mulStage r x p q e a b 0)
    (mulStage r x p q e a b 1) := by pure_rfl

theorem mulRow2 : Pure decision_first_kernel.body 331 10 (mulStage r x p q e a b 1)
    (mulStage r x p q e a b 2) := by pure_rfl

theorem mulRow3 : Pure decision_first_kernel.body 341 10 (mulStage r x p q e a b 2)
    (mulStage r x p q e a b 3) := by pure_rfl

theorem mulRow4 : Pure decision_first_kernel.body 351 10 (mulStage r x p q e a b 3)
    (mulStage r x p q e a b 4) := by pure_rfl

theorem mulRow5 : Pure decision_first_kernel.body 361 10 (mulStage r x p q e a b 4)
    (mulStage r x p q e a b 5) := by pure_rfl

theorem mulRow6 : Pure decision_first_kernel.body 371 10 (mulStage r x p q e a b 5)
    (mulStage r x p q e a b 6) := by pure_rfl

theorem mulRow7 : Pure decision_first_kernel.body 381 10 (mulStage r x p q e a b 6)
    (mulDone r x p q e a b) := by pure_rfl

theorem mulProduct_live (hR : R ≤ 2^35) (hx : x < 2^230) :
    Live (mulDone (u R) x p q e a b) (mulProduct R x p q e a b) :=
  have lt : x < 2^256 := by omega
  ⟨congrArg some (mulTop_eq hR lt),congrArg some (mulCarry_last hR lt),
    congrArg some (mulOut_eq hR 7),congrArg some (mulOut_eq hR 6),
    congrArg some (mulOut_eq hR 5),congrArg some (mulOut_eq hR 4),
    congrArg some (mulOut_eq hR 3),congrArg some (mulOut_eq hR 2),
    congrArg some (mulOut_eq hR 1),congrArg some (mulOut_eq hR 0),
    congrArg some (low32_word x 4),congrArg some (low32_word x 5),
    congrArg some (low32_word x 6),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    trivial⟩

/-- Instructions 310 to 390 leave the nine words of `x * (2 R)` and the carry above the
eighth word, and keep the words of `x` with registers 234, 233, 224, 6 and 7. -/
theorem mulRun (hc : (P.env t).code = decision_first_kernel.body)
    (hw : (P.env t).window = 0) (hR : R ≤ 2^35) (hx : x < 2^230)
    (hs : Abs s 310 (mulStart R x p q e a b)) :
    ∃ z, Lane P t W M N s z blank ∧ Abs z 391 (mulProduct R x p q e a b) := by
  have h : Reach P t W M N s 310 _ := ⟨s,Lane.nil s,hs⟩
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
