import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionLocal
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionAdd
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordGate

/-!
# Instructions 811 to 823 of decision_first_kernel

The leader compares the eight words of the sum with the eight words of the constant
256, both read back from its local arrays, from the top word down. Register 725 counts
the words that remain. The first unequal pair decides the comparison. A smaller word
of the sum falls through to instruction 824 and any other outcome lands on 835.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4400000

variable {base w : ℕ} {key draw work coins : Buffer} {heap : List Alloc} {N m : Mem} {s : Thread}
  {x y i : ℕ} {acc : ℕ}

def initial : Lex.Site := ⟨810,725,8,false,835,6,7⟩

theorem initial_code : Lex.Gate initial (kernel base w).body :=
  ⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,(fun h => by cases h),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

private theorem arrays (base w : ℕ) (key draw work coins : Buffer) (heap : List Alloc) :
    Lex.Arrays initial ((machine base w key draw work coins heap).env threadZero)
      externalByte (Stack.image x 256 m) x 256 1572864 1572896 := by
  refine ⟨by decide,by decide,?_,?_⟩
  · intro j hj
    change j < 8 at hj
    simpa only [Stack.words,ite_eq_left hj] using
      Stack.load (m := m) (x := x) (y := 256) base w key draw work coins heap (show j < 16 by omega)
  · intro j hj
    change j < 8 at hj
    have h := Stack.load (m := m) (x := x) (y := 256) base w key draw work coins heap
      (show 8+j < 16 by omega)
    rw [Stack.words,ite_eq_right (by omega),show 8+j-8 = j by omega,
      show 1572864+4*(8+j) = 1572896+4*j by omega] at h
    exact h

private theorem below {ρ : SymRegs} {j : ℕ} {v : UInt64}
    (small : ρ.all (fun p => p.1 < 725)) (found : look ρ j = some v) : j < 725 := by
  induction ρ with
  | nil => simp [look] at found
  | cons p tail ih =>
    rcases p with ⟨r,w⟩
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at small
    by_cases e : r = j
    · exact e ▸ small.1
    · apply ih small.2
      simpa [look,e] using found

/-- Instructions 811 to 823 compare the sum with 256 through the leader's local arrays.
A sum below 256 reaches 824 and any other sum reaches 835. -/
theorem compareRun (h₁ : x < 2^230)
    (hs : Abs s 811 ((725,8)::added x y acc 1572864 1572896)) :
    ∃ z, Lane (machine base w key draw work coins heap) threadZero externalByte
        (Stack.image x 256 m) N s z blank ∧
      Abs z (if x < 256 then 824 else 835) (added x y acc 1572864 1572896) := by
  have hc : ((machine base w key draw work coins heap).env threadZero).code =
      (kernel base w).body := rfl
  have start : Lex.Start initial s 8 1572864 1572896 :=
    ⟨hs.1,hs.2.1,hs.2.2 725 8 rfl,hs.2.2 6 1572864 rfl,hs.2.2 7 1572896 rfl⟩
  obtain ⟨z,p,f⟩ := (initial_code (base := base) (w := w)).loop (N := N) hc (arrays (m := m) base w key draw work coins heap)
    (lt_trans h₁ (by decide)) (by decide) start
  refine ⟨z,p.path,p.safe,p.line,?_⟩
  intro r v h
  have lt := below rfl h
  rw [f r lt]
  apply hs.2.2
  simpa [look,show 725 ≠ r by omega] using h

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
