import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetColumn

/-!
# The descending digit loop on one input coefficient

Each accepted digit updates the signed remainder and resumes at the
position immediately following the scalar draw. A missing suffix ends
the column. The exact remainder supplies digit zero.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Column
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


open SigabaNeo.Lattices.Trapdoor.MP12 Profile Stream Geometric
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile
open Read (attempts)
open Sampling (cursor)

variable {α : Type} {f : Tape} {v : ZMod 2013265921}

inductive Descent (f : Tape) : (i : ℕ) → ℕ → ℤ → Option (ZV (i+1)) → Prop
  | last {k x} : Descent f 0 k x (some (fun _ => x))
  | failed {i k x} (hi : i < 30) (draw : Sampling.Trace f (digitSlot i hi x) k none) :
      Descent f (i+1) k x none
  | more {i k x j l z} (hi : i < 30)
      (draw : Sampling.Trace f (digitSlot i hi x) k (some (j,l)))
      (rest : Descent f i l (Digits.remaining 2 i x j) z) :
      Descent f (i+1) k x (z.map (fun u => Fin.snoc u j))

theorem descent (f : Tape) (i : ℕ) (hi : i ≤ 30) (k : ℕ) (x : ℤ) :
    ∃ z, Descent f i k x z := by
  induction i generalizing k x with
  | zero => exact ⟨_,.last⟩
  | succ i ih =>
    obtain ⟨o,h⟩ := Sampling.trace f (digitSlot i hi x) (digit_words i hi x) k
    rcases o with _ | ⟨j,l⟩
    · exact ⟨_,.failed hi h⟩
    · obtain ⟨_,rest⟩ := ih (Nat.le_of_succ_le hi) l (Digits.remaining 2 i x j)
      exact ⟨_,.more hi h rest⟩

theorem Descent.run {i k : ℕ} {x : ℤ} {z : Option (ZV (i+1))} (tr : Descent f i k x z)
    (hi : i ≤ 30) (finish : ZV (i+1) → α) :
    (cursor f k).run (descendingScript radix i hi x finish) = z.map finish := by
  induction tr with
  | @last k x =>
    exact Gates.run_done (cursor f k) (finish (fun _ => x)) (columnStep 2 30)
  | @failed i k x h draw =>
    exact draw.run (digit_words i h x)
      (fun j => descendingScript radix i (Nat.le_of_succ_le h) (Digits.remaining 2 i x j)
        (fun u => finish (Fin.snoc u j)))
  | @more i k x j l z h draw rest ih =>
    have eq := draw.run (digit_words i h x)
      (fun j => descendingScript radix i (Nat.le_of_succ_le h) (Digits.remaining 2 i x j)
        (fun u => finish (Fin.snoc u j)))
    refine eq.trans ?_
    rw [Option.map_map]
    exact ih (Nat.le_of_succ_le h) (fun u => finish (Fin.snoc u j))

inductive Trace (f : Tape) (v : ZMod 2013265921) : Option (ZV 31) → Prop
  | failed (draw : Sampling.Trace f (liftSlot v) 0 none) : Trace f v none
  | lifted {j k z} (draw : Sampling.Trace f (liftSlot v) 0 (some (j,k)))
      (rest : Descent f 30 k (Radix.liftTarget v j) z) : Trace f v z

theorem trace (f : Tape) (v : ZMod 2013265921) :
    Trace f v ((cursor f 0).run (Gates.lifting radix v id)) := by
  obtain ⟨o,draw⟩ := Sampling.trace f (liftSlot v) (lift_words v) 0
  have eq := draw.run (lift_words v)
    (fun j => descendingScript radix 30 le_rfl (Radix.liftTarget v j) id)
  refine (congrArg (Trace f v) eq).mpr ?_
  rcases o with _ | ⟨j,k⟩
  · exact .failed draw
  · obtain ⟨z,tr⟩ := descent f 30 le_rfl k (Radix.liftTarget v j)
    apply Trace.lifted draw
    change Descent f 30 k (Radix.liftTarget v j)
      ((cursor f k).run (descendingScript radix 30 le_rfl (Radix.liftTarget v j) id))
    rw [tr.run le_rfl,Option.map_id]
    exact tr

theorem trace_read (pr : Profile 2013265921 2 31 (G 2) 0) (v : ZMod 2013265921)
    (f : Tape) (i : Fin 1024) :
    Trace (words f i.val) v (Lanes.read (gadgetScript pr v) (columnWords 2 31)
      (online f (Fintype.equivFin _ ((),i)))) := by
  rw [read]
  exact trace _ _

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Column
