import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetJob
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetGrid
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRadixRead
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStatusSteps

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
open Geometric
open RadixTrace (words cursor)

variable {p : Params}

/-- Preconditions for the launch used by the CUDA controller. -/
structure Ready (p : Params) (f : Tape) (a : Values) : Prop extends Setup p f a where
  blocks : p.blocks = 128
  zero : (Status.status p).Has (Entry.machine p).init 0

namespace Values

def invalid (a : Values) (k : ℕ) : UInt64 := if a.target k < Entry.modulus then 0 else 1

def diff (a : Values) (k : ℕ) : ZMod 2013265921 := (a.target k : ZMod 2013265921) - a.ap k

variable {b w : ℕ}

/-- The result of the column on the exact strided input tape. -/
noncomputable def column (a : Values) (cfg : Profile 2013265921 b w (Profile.G b) 0)
    (f : Tape) (k : ℕ) : Option (ZV w) :=
  if a.target k < Entry.modulus ∧ a.status = 0 then
    ((cursor (words b w f k) (columnWords b w) 0).run
      (columnScript cfg.prefixRadix (w - Nat.clog b 2013265921) (a.diff k))).map
        (RadixTrace.digits cfg.count)
  else none

noncomputable def code (a : Values) (cfg : Profile 2013265921 b w (Profile.G b) 0) (f : Tape) (k : ℕ) : ℕ :=
  if (a.column cfg f k).isNone then Status.verdict (a.invalid k) a.status else 0

noncomputable def cap (a : Values) (cfg : Profile 2013265921 b w (Profile.G b) 0) (f : Tape) : ℕ :=
  Finset.univ.sup fun k : Fin 1024 => a.code cfg f k.val

noncomputable def report (a : Values) (cfg : Profile 2013265921 b w (Profile.G b) 0) (f : Tape) (t : Id p) : ℕ :=
  if lane t = 0 then a.code cfg f (coeff t) else 0

variable (a : Values) (cfg : Profile 2013265921 b w (Profile.G b) 0) (f : Tape)

theorem code_le (k : Fin 1024) : a.code cfg f k.val ≤ a.cap cfg f :=
  Finset.le_sup (s := Finset.univ) (f := fun i : Fin 1024 => a.code cfg f i.val)
    (Finset.mem_univ k)

theorem limit (blocks : p.blocks = 128) (t : Id p) : a.report cfg f t ≤ a.cap cfg f := by
  unfold report
  split
  · exact a.code_le cfg f ⟨_,coeff_lt blocks t⟩
  exact Nat.zero_le _

theorem maximum (blocks : p.blocks = 128) :
    ∃ t : Id p, a.report cfg f t = a.cap cfg f := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 1024))
    Finset.univ_nonempty (fun i : Fin 1024 => a.code cfg f i.val)
  have inside : i.val < 8*p.blocks := by rw [blocks]; exact i.isLt
  obtain ⟨t,ht,lead⟩ := Broadcast.exists_lane inside (by decide : 0 < 8)
  refine ⟨t,?_⟩
  rw [report,ite_eq_left lead,show coeff t = i.val from ht]
  exact hi.symm

theorem cap_zero : a.cap cfg f = 0 ↔ ∀ i : Fin 1024, (a.column cfg f i.val).isSome := by
  constructor
  · intro h i
    have small := a.code_le cfg f i
    rw [h,code] at small
    cases e : a.column cfg f i.val with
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
    cases e : a.column cfg f i.val <;> rw [e] at hi
    · contradiction
    exact le_rfl

end Values

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
