import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetVote
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTail
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRelay

/-!
# The two scalar draws in a column

Both PTX sites run the same ballot, broadcast and retry protocol. The
digit site additionally keeps the unrounded target and the digit index.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id lane)

inductive Draw where
  | lift (v : ZMod 2013265921)
  | digit (i : ℕ) (x : ℤ) (hi : i < 30) (hx : Column.Bounded (i+1) x)

namespace Draw

variable {p : Params}

def param : Draw → Trial.Params
  | .lift v => Trial.lift v
  | .digit i x _ _ => Trial.digit i x

theorem valid (d : Draw) : Trial.Valid d.param := by
  cases d with
  | lift v => exact (Trial.lift_binding v).valid
  | digit i x hi hx => exact (Trial.digit_binding i hi x hx).valid

def Start (d : Draw) (c : ℕ) (t : Id p) (s : Thread) : Prop :=
  match d with
  | .lift v => Tail.liftNext t v c s
  | .digit i x _ _ => Tail.digitNext t i x c s

def End (d : Draw) (o : Option (ℤ × ℕ)) (t : Id p) (s : Thread) : Prop :=
  match d, o with
  | .lift _, none => Abs s 5019 (Context.complete t 0 1)
  | .digit .., none => Abs s 4961 (Context.missing t)
  | .lift v, some (j,c) => Abs s 2494 (Context.lifted t v j c)
  | .digit i x _ _, some (j,c) => Abs s 4961 (Context.accepted t i x j c)

def ballot : Draw → Ballot.Site
  | .lift _ => Ballot.first
  | .digit .. => Ballot.second

def accept : Draw → Shuffle.Site
  | .lift _ => Shuffle.accept₁
  | .digit .. => Shuffle.accept₂

def relay : Draw → Relay.Stage
  | .lift _ => Relay.first
  | .digit .. => Relay.second

noncomputable def codes (d : Draw) (f : ℕ → Word64) (l : ℕ) : ℕ :=
  Sum.DecisionFirst.FP.code (Trial.verdict d.param (f l))

theorem small (d : Draw) (f : ℕ → Word64) (l : ℕ) : d.codes f l ≤ 2 := by
  unfold codes
  rcases Trial.verdict d.param (f l) with _ | _ | _ <;> decide

noncomputable def offered (d : Draw) (f : ℕ → Word64) (c : ℕ) (t : Id p) : SymRegs :=
  match d with
  | .lift v => Pitch.first t v c (f (lane t))
  | .digit i x _ _ => Pitch.second t i x c (f (lane t))

/-- The three values returned by the first three shuffles. -/
def Sent (d : Draw) (f : ℕ → Word64) (c w : ℕ) (t : Id p) (s : Thread) : Prop :=
  Abs s (d.relay.test.pc+1)
    (d.relay.payload (Vote.value d.param f) (d.codes f) c w (lane t) ++ d.offered f c t)

/-- Registers just past the acceptance shuffle. -/
def Received (d : Draw) (c : ℕ) (j : ℤ) (next : ℕ) (b : Bool) (t : Id p) (s : Thread) : Prop :=
  match d with
  | .lift v => Abs s 2486 (Tail.first t v c j next b)
  | .digit i x _ _ => Abs s 4950 (Tail.second t i x c j next b)

def frame (d : Draw) : Scalar.Depot.Frame :=
  match d with
  | .lift _ => Scalar.Resolve.gadgetA.f
  | .digit .. => Scalar.Resolve.gadgetB.f

/-- Only the winning lane may replace its initial flag with an exact comparison. -/
noncomputable def flags (d : Draw) (f : ℕ → Word64) (w : ℕ) (b : Bool) (l : ℕ) : ℕ :=
  if l = w then b.toNat else if d.codes f l = 1 then 1 else 0

def Ready (d : Draw) (f : ℕ → Word64) (k c w n : ℕ) (b : Bool)
    (t : Id p) (s : Thread) : Prop :=
  d.accept.Ready (d.flags f w b) w (k%4) (lane t) s ∧
    d.Received c (Trial.value d.param (f w)) n b t (d.accept.cast (d.flags f w b) w s)

end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
