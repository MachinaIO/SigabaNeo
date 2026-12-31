import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionAddWords

/-!
# Instructions 458 to 492 of decision_first_kernel

The kernel adds two eight-word values and the constant 256. Register 440 receives the
64-bit accumulator of word 6 and register 444 receives word 7 of the sum.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {x y : ℕ} {a b c d e : UInt64}

/-- Registers on arrival at instruction 458. Register `232-i` holds word `i` of `x`,
registers 333, 343 and 353 repeat words 4 to 6, and registers 375 to 398 hold the words
of `y`. The last five registers pass through unchanged. -/
def addends (x y : ℕ) (a b c d e : UInt64) : SymRegs :=
  [(232,u (Fixed.word x 0)),(231,u (Fixed.word x 1)),(230,u (Fixed.word x 2)),
    (229,u (Fixed.word x 3)),(228,u (Fixed.word x 4)),(227,u (Fixed.word x 5)),
    (226,u (Fixed.word x 6)),(225,u (Fixed.word x 7)),(333,u (Fixed.word x 4)),
    (343,u (Fixed.word x 5)),(353,u (Fixed.word x 6)),(375,u (Fixed.word y 0)),
    (378,u (Fixed.word y 1)),(381,u (Fixed.word y 2)),(384,u (Fixed.word y 3)),
    (387,u (Fixed.word y 4)),(390,u (Fixed.word y 5)),(393,u (Fixed.word y 6)),
    (398,u (Fixed.word y 7)),(234,a),(233,b),(224,c),(6,d),(7,e)]

/-- Registers on arrival at instruction 493. -/
def added (x y : ℕ) (a b c d e : UInt64) : SymRegs :=
  (444,u (Fixed.word (x+y+256) 7))::(440,addAcc x y 6)::addends x y a b c d e

theorem addWords : Pure decision_first_kernel.body 458 35 (addends x y a b c d e)
    ((444,addTop x y)::(440,addAcc x y 6)::addends x y a b c d e) :=
  ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

/-- A lane runs instructions 458 to 492 without a store and reaches 493 with the inputs
kept, word 7 of `x + y + 256` in register 444 and accumulator 6 in register 440. -/
theorem addRun (hc : (P.env t).code = decision_first_kernel.body)
    (hw : (P.env t).window = 0) (hs : Abs s 458 (addends x y a b c d e)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 493 (added x y a b c d e) := by
  obtain ⟨z,l,hz⟩ := addWords.run (R := R) (M := M) (N := N) hc hw hs
  rw [addTop_eq] at hz
  exact ⟨z,l,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
