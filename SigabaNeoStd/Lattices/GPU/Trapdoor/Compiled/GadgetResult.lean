import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetJob
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetGrid
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetColumnTrace

/-!
# Per-coefficient outcomes and the maximum status word

A noncanonical input raises status 2, even when the proposal has
already failed. Otherwise a previous failure propagates, and running
out of tape on an accepted proposal raises status 1.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open SigabaNeo.Lattices.Trapdoor.MP12
open Entry (Params Id coeff lane)
open Column (words)

variable {p : Params}

/-- Preconditions for the launch used by the CUDA controller. -/
structure Ready (p : Params) (f : Tape) (a : Values) : Prop extends Setup p f a where
  blocks : p.blocks = 128
  zero : (Status.status p).Has (Entry.machine p).init 0

namespace Values

def invalid (a : Values) (k : ℕ) : UInt64 := if a.target k < Entry.modulus then 0 else 1

def diff (a : Values) (k : ℕ) : ZMod 2013265921 := (a.target k : ZMod 2013265921) - a.ap k

noncomputable def column (a : Values) (f : Tape) (k : ℕ) : Option (ZV 31) :=
  if a.target k < Entry.modulus ∧ a.status = 0 then
    (Sampling.cursor (words f k) 0).run (Gates.lifting Column.radix (a.diff k) id)
  else none

noncomputable def code (a : Values) (f : Tape) (k : ℕ) : ℕ :=
  if (a.column f k).isNone then Status.verdict (a.invalid k) a.status else 0

noncomputable def cap (a : Values) (f : Tape) : ℕ :=
  Finset.univ.sup fun k : Fin 1024 => a.code f k.val

noncomputable def report (a : Values) (f : Tape) (t : Id p) : ℕ :=
  if lane t = 0 then a.code f (coeff t) else 0

variable (a : Values) (f : Tape)

theorem code_le (k : Fin 1024) : a.code f k.val ≤ a.cap f :=
  Finset.le_sup (s := Finset.univ) (f := fun i : Fin 1024 => a.code f i.val)
    (Finset.mem_univ k)

theorem limit (blocks : p.blocks = 128) (t : Id p) : a.report f t ≤ a.cap f := by
  unfold report
  split
  · exact a.code_le f ⟨_,coeff_lt blocks t⟩
  exact Nat.zero_le _

theorem maximum (blocks : p.blocks = 128) :
    ∃ t : Id p, a.report f t = a.cap f := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 1024))
    Finset.univ_nonempty (fun i : Fin 1024 => a.code f i.val)
  have inside : i.val < 8*p.blocks := by rw [blocks]; exact i.isLt
  obtain ⟨t,ht,lead⟩ := Broadcast.exists_lane inside (by decide : 0 < 8)
  refine ⟨t,?_⟩
  rw [report,ite_eq_left lead,show coeff t = i.val from ht]
  exact hi.symm

theorem cap_zero : a.cap f = 0 ↔ ∀ i : Fin 1024, (a.column f i.val).isSome := by
  constructor
  · intro h i
    have small := a.code_le f i
    rw [h,code] at small
    cases e : a.column f i.val with
    | some => rfl
    | none =>
      rw [e] at small
      exact False.elim ((Status.verdict_pos (a.invalid i.val) a.status).not_ge small)
  · intro h
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro i _
    have hi := h i
    unfold code
    cases e : a.column f i.val <;> rw [e] at hi
    · contradiction
    exact le_rfl

end Values

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
