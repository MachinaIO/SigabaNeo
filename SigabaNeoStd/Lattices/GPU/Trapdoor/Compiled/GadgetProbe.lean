import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetParameters
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRequest

/-!
# One ballot on a strided coefficient tape

The guard and the prefix read agree with the cursor even on partial
ballots. An inactive lane offers the register value of the zero word.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Trial
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric
open scoped ENNReal
open Column (radix words)
open Sampling (cursor)
open Lanes (probe)

variable {m : ℕ} {ε : ℝ≥0∞} {μ : PMF (Option ℤ)} {p : Params}
    {s : Stream.Slot ε m μ}

/-- The instructions and the scalar script consume the same word. -/
structure Binding (p : Params) (s : Stream.Slot ε m μ) : Prop where
  valid : Valid p
  one : s.words = 1
  ask_eq : ∀ v, s.read v = ask p (v ⟨0,s.positive⟩)

theorem lift_binding (v : ZMod 2013265921) :
    Binding (lift v) (Column.liftSlot v) := by
  let := (lift_scale radix).ne
  exact ⟨(lift_matches v).toValid,Column.lift_words v,(lift_matches v).request⟩

theorem digit_binding (i : ℕ) (hi : i < 30) (x : ℤ) (hx : Column.Bounded (i+1) x) :
    Binding (digit i x) (Column.digitSlot i hi x) := by
  let := (digit_scale radix i hi).ne
  exact ⟨(digit_matches i hi x hx).toValid,Column.digit_words i hi x,
    (digit_matches i hi x hx).request⟩

theorem Binding.probe_eq (b : Binding p s) (f : Tape) (i k j : ℕ) :
    probe (cursor (words f i) k) s j = ask p (words f i (k+j)) := by
  let c := cursor (words f i) k
  have left : (c.skip (j*s.words)).left = Read.attempts - (k+j) := by
    simp only [c,cursor,Lanes.Cursor.left,Lanes.Cursor.skip,b.one,Nat.mul_one]
  by_cases ok : k+j < Read.attempts
  · have yes : s.words ≤ (c.skip (j*s.words)).left := by rw [left,b.one]; omega
    simp only [probe,show s.words ≤
      ((cursor (words f i) k).skip (j*s.words)).left from yes,↓reduceIte,b.ask_eq]
    exact congrArg (ask p) (congrArg (words f i) (by
      change k+j*s.words+0 = k+j
      rw [b.one,Nat.mul_one,Nat.add_zero]))
  · have no : ¬s.words ≤ (c.skip (j*s.words)).left := by rw [left,b.one]; omega
    have far : words f i (k+j) = 0 := ite_eq_right ok
    rw [far,b.valid.zero]
    simp only [probe,show ¬s.words ≤
      ((cursor (words f i) k).skip (j*s.words)).left from no,↓reduceIte]

theorem Binding.vote (b : Binding p s) (f : Tape) (i k j : ℕ) :
    Lanes.active (probe (cursor (words f i) k) s j) =
      decide (Sum.DecisionFirst.FP.code (verdict p (words f i (k+j))) ≠ 0) := by
  rw [b.probe_eq,Trial.vote]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Trial
