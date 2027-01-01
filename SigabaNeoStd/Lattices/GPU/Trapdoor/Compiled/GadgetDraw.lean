import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetVote
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRelay
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetResolve

/-!
# One scalar draw in the gadget kernel

The current stage determines the scalar parameters. The ballot,
relay, tie comparison and retry logic are shared by all stages.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Entry (Params Id lane)

structure Draw (p : Params) where
  state : LoopState
  param : Trial.Params
  ready : state.Ready p.base p.width param

namespace Draw

variable {p : Params}

theorem valid (d : Draw p) : Trial.Valid d.param := d.ready.valid

def Start (d : Draw p) (c : ℕ) (t : Id p) (s : Thread) : Prop :=
  if c+d.param.step ≤ Read.stop p then Abs s 313 (Context.ballot t d.state d.param c)
    else Abs s 2618 (Context.missing t d.state)

def End (d : Draw p) (o : Option (ℤ × ℕ)) (t : Id p) (s : Thread) : Prop :=
  match o with
  | none => Abs s 2618 (Context.missing t d.state)
  | some (j,c) => Abs s 2618 (Context.done t d.state j c)

/-- Position immediately after consuming the prefix of the winner. -/
abbrev next (d : Draw p) (c w : ℕ) := c+(w+1)*d.param.step

noncomputable def codes (d : Draw p) (f : ℕ → Trial.Prefix) (l : ℕ) : ℕ :=
  Sum.DecisionFirst.FP.code (Trial.verdict d.param (f l))

theorem small (d : Draw p) (f : ℕ → Trial.Prefix) (l : ℕ) : d.codes f l ≤ 2 := by
  unfold codes
  rcases Trial.verdict d.param (f l) with _ | _ | _ <;> decide

noncomputable def offered (d : Draw p) (f : ℕ → Trial.Prefix) (c : ℕ) (t : Id p) : SymRegs :=

  Screen.offered t d.state d.param c (f (lane t))

/-- State after the winning value and verdict have been broadcast. -/
def Sent (d : Draw p) (f : ℕ → Trial.Prefix) (c w : ℕ) (t : Id p) (s : Thread) : Prop :=
  Abs s 522
    (Relay.site.payload (Vote.value d.param f) (d.codes f) (d.next c w) w (lane t) ++
      d.offered f c t)

def Received (d : Draw p) (j : ℤ) (n : ℕ) (b : Bool) (t : Id p) (s : Thread) : Prop :=
  Abs s 2607 ((2342,u b.toNat)::(453,u (LiftFix.lo j))::Context.ballot t d.state d.param n)

/-- Only the winning lane may replace its initial flag with an exact comparison. -/
noncomputable def flags (d : Draw p) (f : ℕ → Trial.Prefix) (w : ℕ) (b : Bool) (l : ℕ) : ℕ :=
  if l = w then b.toNat else if d.codes f l = 1 then 1 else 0

def Ready (d : Draw p) (f : ℕ → Trial.Prefix) (k w n : ℕ) (b : Bool)
    (t : Id p) (s : Thread) : Prop :=
  Shuffle.accept.Ready (d.flags f w b) w (k%4) (lane t) s ∧
    d.Received (Trial.value d.param (f w)) n b t (Shuffle.accept.cast (d.flags f w b) w s)

end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
