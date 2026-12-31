import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Grid
import SigabaNeoStd.GPU.PTX.Block.Warps

/-!
# Joining blocks with private writes, including in-place inputs
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 410000

variable {n : ℕ} {P : Machine (Block.Threads n)} {r w : Fin n → WriteSet}

def stopped (P : Machine (Block.Threads n)) (d : Fin n) (z : State (Block.Threads n)) :=
  ∀ t, blockOf d t → (z.thread t).pc = (P.env t).code.length ∧ (z.thread t).fault = false

/-- Every written byte comes from its unique block. The other bytes are
preserved. Each block can use an independent description of its post-state. -/
theorem joinBlocks (post : Fin n → State (Block.Threads n))
    (split : ∀ i j l, w i l → r j l ∨ w j l → i = j)
    (go : ∀ c, Block.Spec P (blockOf c) 2 (r c) (w c) (initial P) (post c))
    (stop : ∀ c, stopped P c (post c)) :
    ∃ z, Result P z ∧ (∀ c l, w c l → z.mem l = (post c).mem l) ∧
      (∀ l, (¬∃ c, w c l) → z.mem l = P.init l) := by
  classical
  let A l := ∃ c, w c l
  let z : State (Block.Threads n) := ⟨fun t => (post t.1).thread t,
    fun l => if h : A l then (post h.choose).mem l else P.init l⟩
  have changed (c) (l) (hw : w c l) : z.mem l = (post c).mem l := by
    have h : A l := ⟨c,hw⟩
    have e := split h.choose c l h.choose_spec (.inr hw)
    exact (dite_eq_left h).trans (congrArg (fun j => (post j).mem l) e)
  have keep (l) (h : ¬A l) : z.mem l = P.init l := dite_eq_right h
  have halt : Ended P z := fun t => stop t.1 t rfl
  have part : Partition (fun _ => True) (fun _ => True) A blockOf r w :=
    ⟨fun t => ⟨fun _ => ⟨t.1,rfl⟩,fun _ => trivial⟩,
      fun _ _ _ a b => (Eq.symm a).trans b,fun _ _ _ => trivial,fun _ => Iff.rfl,split⟩
  have run : Block.Spec P (fun _ => True) 2 (fun _ => True) A (initial P) z := by
    refine Block.Spec.parallel part ?_ (fun t _ => .inl (halt t).1)
    intro c
    refine (go c).change (.refl _) ⟨?_,fun l h => (changed c l h).symm⟩
    exact fun t ht => congrArg (fun j => (post j).thread t) (Eq.symm ht)
  refine ⟨z,⟨halt,?_⟩,changed,keep⟩
  simpa only [or_true] using run.frame (U := fun _ => True) (fun l _ => keep l)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
