import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionLocal
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionAdd
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordGate

/-!
# Instructions 504 to 516 of decision_first_kernel

The leader compares the eight words of the sum with the eight words of the constant
256, both read back from its local arrays, from the top word down. Register 447 counts
the words that remain. The first unequal pair decides the comparison. A smaller word
of the sum falls through to instruction 517 and any other outcome lands on 528.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {key draw work coins : Buffer} {heap : List Alloc} {N m : Mem} {s : Thread}
  {x y i : ℕ} {a b c : UInt64}

def initial : Lex.Site := ⟨503,447,8,false,528,6,7⟩

theorem initial_code : Lex.Gate initial decision_first_kernel.body :=
  ⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,(fun h => by cases h),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

private theorem arrays (key draw work coins : Buffer) (heap : List Alloc) :
    Lex.Arrays initial ((machine key draw work coins heap).env threadZero)
      externalByte (Stack.image x 256 m) x 256 1572864 1572896 := by
  refine ⟨by decide,by decide,?_,?_⟩
  · intro j hj
    change j < 8 at hj
    simpa only [Stack.words,ite_eq_left hj] using
      Stack.load (m := m) (x := x) (y := 256) key draw work coins heap (show j < 16 by omega)
  · intro j hj
    change j < 8 at hj
    have h := Stack.load (m := m) (x := x) (y := 256) key draw work coins heap
      (show 8+j < 16 by omega)
    rw [Stack.words,ite_eq_right (by omega),show 8+j-8 = j by omega,
      show 1572864+4*(8+j) = 1572896+4*j by omega] at h
    exact h

private theorem below {ρ : SymRegs} {j : ℕ} {v : UInt64}
    (small : ρ.all (fun p => p.1 < 447)) (found : look ρ j = some v) : j < 447 := by
  induction ρ with
  | nil => simp [look] at found
  | cons p tail ih =>
    rcases p with ⟨r,w⟩
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at small
    by_cases e : r = j
    · exact e ▸ small.1
    · apply ih small.2
      simpa [look,e] using found

/-- Instructions 504 to 516 compare the sum with 256 through the leader's local arrays.
A sum below 256 reaches 517 and any other sum reaches 528. -/
theorem compareRun (h₁ : x < 2^230)
    (hs : Abs s 504 ((447,8)::added x y a b c 1572864 1572896)) :
    ∃ z, Lane (machine key draw work coins heap) threadZero externalByte
        (Stack.image x 256 m) N s z blank ∧
      Abs z (if x < 256 then 517 else 528) (added x y a b c 1572864 1572896) := by
  have hc : ((machine key draw work coins heap).env threadZero).code =
      decision_first_kernel.body := rfl
  have start : Lex.Start initial s 8 1572864 1572896 :=
    ⟨hs.1,hs.2.1,hs.2.2 447 8 rfl,hs.2.2 6 1572864 rfl,hs.2.2 7 1572896 rfl⟩
  obtain ⟨z,p,f⟩ := initial_code.loop (N := N) hc (arrays (m := m) key draw work coins heap)
    (lt_trans h₁ (by decide)) (by decide) start
  refine ⟨z,p.path,p.safe,p.line,?_⟩
  intro r v h
  have lt := below rfl h
  rw [f r lt]
  apply hs.2.2
  simpa [look,show 447 ≠ r by omega] using h

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
