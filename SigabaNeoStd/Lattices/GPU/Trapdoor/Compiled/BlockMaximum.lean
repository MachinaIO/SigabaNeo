import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AtomicSum
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Blocks

/-!
# Global maximum of the values published by all block leaders
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 390000

open Maximum

variable {n : ℕ} {P : Machine (CTA n)} {C : List PInstr} {p : Ports}
    {rs : SymRegs} {v : ℕ → ℕ → ℤ} {N : Mem} {R : WriteSet} {W : CTA n → WriteSet}
    {w : Word} {cap : ℕ} {result : CTA n → ℕ}

def published (W : CTA n → WriteSet) (c : Fin n) (l : Loc) :=
  issued W c l ∨ area c.val l

def modified (W : CTA n → WriteSet) (l : Loc) := ∃ c, published W c l

theorem maximum (dev : Device P C) (a : Scatter C p rs) (b : Gather C p rs)
    (free : Private R W) (key : ∀ l, w.owns l → ¬(R l ∨ modified W l))
    (go : ∀ c : Fin n, Begin P p c rs (v c.val) R W N)
    (ready : ∀ c : Fin n, Snapshot c.val (v c.val) N)
    (post : ∀ c : Fin n, Update P p c rs (v c.val) N w result)
    (start : w.Has P.init 0) (le : ∀ t, result t ≤ cap) (attain : ∃ t, result t = cap) :
    Maximum.Executes P (fun l => modified W l ∨ w.owns l)
      (fun y => w.Has y.mem cap ∧ ∀ l, modified W l → y.mem l = N l) := by
  have empty : Separate R W (fun _ => blank) :=
    ⟨free,fun _ _ h => h.elim,fun _ _ _ h => h.elim,
      fun _ _ _ h => h.elim,fun _ _ _ h => h.elim⟩
  let inputs (c : Fin n) (l : Loc) := R l ∨ issued W c l
  have parts : Partition (fun _ => True) (fun l => R l ∨ modified W l)
      (modified W) blockOf inputs (published W) := by
    refine ⟨fun t => ⟨fun _ => ⟨t.1,rfl⟩,fun _ => trivial⟩,
      fun _ _ _ a b => (Eq.symm a).trans b,
      fun c l h => h.imp id (fun e => ⟨c,.inl e⟩),fun _ => Iff.rfl,?_⟩
    intro i j l hi hj
    refine empty.unique i j l (.inl hi) (.inl ?_)
    rcases hj with (h|h)|h
    · exact (empty.free i l (.inl hi) h).elim
    · exact .inl h
    · exact h
  have run : Run P (fun _ => True) 2 w cap result (fun l => R l ∨ modified W l)
      (modified W) (initial P) N := by
    refine Run.parallel parts (fun l h e => key l h (e.elim id .inr)) ?_
    intro c
    obtain ⟨f,pre,hs⟩ := a.publish dev free (go c) (ready c)
    have sep (l : Loc) (h : published W c l) : ¬w.owns l :=
      fun word => key l word (.inr ⟨c,h⟩)
    exact Run.before pre sep (fun _ => Or.inr)
      (b.update dev (ready c) hs (post c) le (fun l h => sep l (.inr h)))
  exact run.finish start attain

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
