import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetLiftEntry
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetBallotSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDigitFloor
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReciprocalDigit

/-!
# The registers that survive a gadget sampling round

The two copies share the lane index, ballot mask, output address and
coefficient. Only register 193 changes between retries of a given draw.
The digit loop also keeps the two words of the unscaled accumulator.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Context
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id coeff lane rows)
open SigabaNeo.Lattices.GPU.Trapdoor Geometric
open LiftFix (lo hi)
open Reciprocal (pair carried)

variable {p : Params} {t : Id p} {i k n : ℕ} {x : ℤ} {v : ZMod 2013265921}

/-- A leader needs this address and the original launch indices even on failure. -/
def destination (t : Id p) : SymRegs :=
  (23,addPtr p.out.addr (8*coeff t)) :: Entry.initial t

def complete (t : Id p) (c flag : UInt64) : SymRegs :=
  (27,flag)::(25,c)::destination t

def fixed (t : Id p) : SymRegs :=
  (192,addPtr p.out.addr (8*(rows+coeff t))) ::
  (190,u (255*2^Ballot.position (coeff t))) :: (188,u (Ballot.position (coeff t))) ::
  (187,u (lane t)) :: (166,0) :: (17,u (coeff t)) :: (16,u p.coins.addr) ::
  (25,0) :: destination t

def saved (t : Id p) (k : ℕ) : SymRegs := (193,u k)::carried (fixed t)

def lift (t : Id p) (v : ZMod 2013265921) (k : ℕ) : SymRegs :=
  let q := Trial.lift v
  (148,u (lo (Trial.center q)))::(150,u (Trial.rem q))::(154,0)::
  (177,u (pair q.a q.b).1)::(185,u (pair q.a q.b).2)::(37,u v.val)::(27,1)::saved t k

/-- At the top of a nonempty digit loop, position n is about to be sampled. -/
def loop (t : Id p) (n : ℕ) (x : ℤ) (k : ℕ) : SymRegs :=
  (2248,u (lo x))::(2252,u (hi x))::(2256,u (normAt 2 n))::(2257,u (2^n))::
    (2258,u n)::saved t k

/-- State outside the reciprocal block and live throughout a digit draw. -/
def retained (t : Id p) (i : ℕ) (x : ℤ) (k : ℕ) : SymRegs :=
  let q := Trial.digit i x
  (2371,u (lo (Trial.center q)))::(2373,u (Trial.rem q))::(2377,0)::
    (2248,u (lo x))::(2252,u (hi x))::(2257,u (2^(i+1)))::(2258,u (i+1))::
    (193,u k)::fixed t

def digit (t : Id p) (i : ℕ) (x : ℤ) (k : ℕ) : SymRegs :=
  Reciprocal.inverted (normAt 2 (i+1)) (normAt 2 i) (retained t i x k)

/-- The accepted integer and the registers reused at the next stage. -/
def lifted (t : Id p) (v : ZMod 2013265921) (j : ℤ) (k : ℕ) : SymRegs :=
  (360,u (lo j))::(37,u v.val)::saved t k

def accepted (t : Id p) (i : ℕ) (x j : ℤ) (k : ℕ) : SymRegs :=
  (2288,1)::(2315,u (lo j))::(2260,u (normAt 2 i))::loop t (i+1) x k

def missing (t : Id p) : SymRegs :=
  (2288,0)::(2315,0)::(25,0)::destination t

theorem lift_round : Live (lift t v k) (Read.round t k) := ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
theorem digit_round : Live (digit t i x k) (Read.round t k) := ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem lift_regs : ∀ e ∈ lift t v k, e.1 < 194 ∧ e.1 ≠ 40 := by
  simp [lift,saved,carried,fixed,destination,Entry.initial]

theorem loop_regs : ∀ e ∈ loop t n x k, DigitHint.written e.1 = false := by
  simp [loop,saved,carried,fixed,destination,Entry.initial,DigitHint.written]

theorem retained_regs : ∀ e ∈ retained t i x k, e.1 < 2386 := by
  simp [retained,fixed,destination,Entry.initial]

theorem digit_regs : ∀ e ∈ digit t i x k, e.1 < 2399 ∧ e.1 ≠ 40 := by
  simp [digit,Reciprocal.inverted,Reciprocal.factors,retained,carried,fixed,
    destination,Entry.initial]

theorem shift (t : Id p) : Read.shift t.2.val = Ballot.position (coeff t) := by
  rw [Ballot.position_eq]
  unfold Read.shift coeff Entry.thread
  omega

theorem lift_start {a b : ℕ} (h : Entry.gap a b = v.val) :
    Live (Lift.initial t a b) (lift t v 0) := by
  unfold Lift.initial Lift.divided Read.prepared
  rw [h,shift,show Read.offset t.2.val = lane t from (Entry.lane_eq t).symm]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Context
