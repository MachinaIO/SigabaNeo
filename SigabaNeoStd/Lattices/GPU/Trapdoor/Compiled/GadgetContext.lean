import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetBallotSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStage
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRows

/-!
# The loop registers shared across the three kinds of draw

The tape cursor is the only register in the ballot frame that changes
on a retry. Registers below 142 are preserved across the whole draw.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Context
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Entry (Params Id coeff lane rows)
open Geometric
open LiftFix (lo hi)
open Reciprocal (pair)

variable {p : Params} {t : Id p} {q : Trial.Params} {d : LoopState} {k : ℕ}

/-- Live registers at the common exit, including the target validity predicate. -/
def destination (t : Id p) : SymRegs :=
  (22,addPtr p.out.addr (8*(rows+coeff t)))::(8,u p.draw.addr)::Entry.initial t

def complete (t : Id p) (bad flag : UInt64) : SymRegs :=
  (26,flag)::(24,bad)::destination t

def fixed (t : Id p) : SymRegs :=
  (117,u (extraCount p.base p.width))::(118,u p.width)::(119,u p.base)::
  (122,u (gadgetHalf p.base))::(123,u (liftHalf p.base (last p.base)))::
  (124,u (digitHalf p.base))::(128,u (lane t))::(130,u (Ballot.position (coeff t)))::
  (132,u (255*2^Ballot.position (coeff t)))::(133,u (Nat.clog p.base 2013265921))::
  (134,u p.base)::(139,0)::(140,0)::(17,u (coeff t))::(16,u p.coins.addr)::complete t 0 1

def steady (t : Id p) (d : LoopState) : SymRegs :=
  (116,u (lo d.x))::(127,u (hi d.x))::(120,u d.scale)::(121,u d.weight)::
  (125,u d.norm)::(138,u d.v.val)::(141,u d.i)::fixed t

def loop (t : Id p) (d : LoopState) (k : ℕ) : SymRegs := (142,u k)::steady t d

def kept (t : Id p) (d : LoopState) (q : Trial.Params) : SymRegs :=
  (176,u (2^q.k))::(223,u (lo (Trial.center q)))::(225,u (Trial.rem q))::(229,0)::
  (238,u (Candidate.pickWide q.k))::(239,u q.step)::
  (242,u (before d.i (extraCount p.base p.width)))::(251,u (lane t*q.step))::
  (252,u (2^q.k-1))::(253,u (8*q.step))::
  (268,u (pair q.a q.b).1)::(262,u (pair q.a q.b).2)::steady t d

def ballot (t : Id p) (d : LoopState) (q : Trial.Params) (k : ℕ) : SymRegs :=
  (142,u k)::kept t d q

def done (t : Id p) (d : LoopState) (j : ℤ) (k : ℕ) : SymRegs :=
  (236,u (lo j))::(237,1)::loop t d k

def missing (t : Id p) (d : LoopState) : SymRegs := (236,0)::(237,0)::steady t d

theorem loop_regs : ∀ e ∈ loop t d k, e.1 < 143 := by
  simp [loop,steady,fixed,complete,destination,Entry.initial]

theorem kept_regs : ∀ e ∈ kept t d q, e.1 < 269 ∧ e.1 ≠ 145 ∧ e.1 ≠ 142 := by
  simp [kept,steady,fixed,complete,destination,Entry.initial]

theorem ballot_regs : ∀ e ∈ ballot t d q k, e.1 < 269 ∧ e.1 ≠ 145 := by
  simp [ballot,kept,steady,fixed,complete,destination,Entry.initial]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Context
