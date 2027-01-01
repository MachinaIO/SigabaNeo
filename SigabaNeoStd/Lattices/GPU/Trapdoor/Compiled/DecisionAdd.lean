import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionOperands
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionAddWords

/-!
# Instructions 769 to 799 of decision_first_kernel

The kernel adds two eight-word values and the constant 256. Register 718 receives the
64-bit accumulator of word 6 and register 722 receives word 7 of the sum.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

variable {radix width : ℕ}
variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {x y : ℕ} {acc : ℕ} {d e : UInt64}

/-- The rounded product and all seven widened words reach the addition. -/
def addends (x y acc : ℕ) (d e : UInt64) : SymRegs :=
  [(657,u (Fixed.word y 0)),(660,u (Fixed.word y 1)),(663,u (Fixed.word y 2)),
    (666,u (Fixed.word y 3)),(669,u (Fixed.word y 4)),(672,u (Fixed.word y 5)),
    (675,u (Fixed.word y 6)),(680,u (Fixed.word y 7))] ++ widened x ++ mulKeep x acc d e

/-- Registers on arrival at instruction 800. -/
def added (x y : ℕ) (acc : ℕ) (d e : UInt64) : SymRegs :=
  (722,u (Fixed.word (x+y+256) 7))::(718,addAcc x y 6)::addends x y acc d e

theorem addWords : Pure (kernel radix width).body 769 31 (addends x y acc d e)
    ((722,addTop x y)::(718,addAcc x y 6)::addends x y acc d e) :=
  ⟨rfl,fun _ _ _ _ => (by live)⟩

/-- A lane runs instructions 769 to 799 without a store and reaches 800 with the inputs
kept, word 7 of `x + y + 256` in register 722 and accumulator 6 in register 718. -/
theorem addRun (hc : (P.env t).code = (kernel radix width).body)
    (hw : (P.env t).window = 0) (hs : Abs s 769 (addends x y acc d e)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 800 (added x y acc d e) := by
  obtain ⟨z,l,hz⟩ := addWords.run (R := R) (M := M) (N := N) hc hw hs
  rw [addTop_eq] at hz
  exact ⟨z,l,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
