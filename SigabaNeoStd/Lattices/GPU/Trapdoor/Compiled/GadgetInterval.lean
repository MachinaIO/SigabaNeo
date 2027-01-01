import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetFloat
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetFrames

/-!
# Execution of the two directed endpoints at any supported width
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Interval
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

open Lachesis.Float
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open LiftFix (Yields)
open Distance (Trace)
open Distance.Trace (block enter push)

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {base w a b d g : ℕ} {γ : SymRegs}

def inputs (d a b : ℕ) : LiftFix.Words :=
  [(335,d%2^64),(336,d/2^64),(268,(Reciprocal.pair a b).1),(262,(Reciprocal.pair a b).2)]

def computed (d a b g : ℕ) : LiftFix.Words :=
  [(348,(ends d a b g).1),(350,(ends d a b g).2)]

def written (r : ℕ) : Bool := decide (337 ≤ r ∧ r ≤ 350)

private theorem endpoints (hg : Geometric.gLog base ≤ 34) (hd : d < 2^128)
    (ha : 0 < a ∧ a < 2^64) (hb : 0 < b ∧ b < 2^64) :
    Yields (((kernel base w).body.drop 396).take 14) (inputs d a b)
      (computed d a b (Geometric.gLog base)) := by
  let l := Geometric.gLog base
  have ar := words hg hd ha hb
  refine Yields.alu (ws := [d/2^64]) (v := fromWord .rm (d/2^64))
    rfl rfl ar.high.down rfl ?_
  refine Yields.flt (ws := [fromWord .rm (d/2^64),Reciprocal.scale64])
    ar.topDown rfl rfl rfl ?_
  refine Yields.alu (ws := [d%2^64]) (v := fromWord .rm (d%2^64))
    rfl rfl ar.low.down rfl ?_
  refine Yields.flt (ws := [top .rm d,fromWord .rm (d%2^64)])
    ar.wholeDown rfl rfl rfl ?_
  refine Yields.flt (ws := [whole .rm d,inverseBits l])
    ar.scaledDown rfl rfl rfl ?_
  refine Yields.alu (ws := [d/2^64]) (v := fromWord .rp (d/2^64))
    rfl rfl ar.high.up rfl ?_
  refine Yields.flt (ws := [fromWord .rp (d/2^64),Reciprocal.scale64])
    ar.topUp rfl rfl rfl ?_
  refine Yields.alu (ws := [d%2^64]) (v := fromWord .rp (d%2^64))
    rfl rfl ar.low.up rfl ?_
  refine Yields.flt (ws := [top .rp d,fromWord .rp (d%2^64)])
    ar.wholeUp rfl rfl rfl ?_
  refine Yields.flt (ws := [whole .rp d,inverseBits l])
    ar.scaledUp rfl rfl rfl ?_
  refine Yields.flt (ws := [scaled .rm d l,scaled .rm d l])
    ar.squareDown rfl rfl rfl ?_
  refine Yields.flt (ws := [(squares d l).1,(Reciprocal.pair a b).1])
    ar.lower rfl rfl rfl ?_
  refine Yields.flt (ws := [scaled .rp d l,scaled .rp d l])
    ar.squareUp rfl rfl rfl ?_
  refine Yields.flt (ws := [(squares d l).2,(Reciprocal.pair a b).2])
    ar.upper rfl rfl rfl ?_
  exact ⟨_,rfl,rfl,rfl,trivial⟩

theorem run (hc : (P.env t).code = (kernel base w).body)
    (scale : g = Geometric.gLog base) (hg : g ≤ 34) (hd : d < 2^128)
    (ha : 0 < a ∧ a < 2^63) (hb : 0 < b ∧ b < 2^63)
    (outside : ∀ e ∈ γ, written e.1 = false) (hs : Abs s 396 γ)
    (req : Trace.reads γ (inputs d a b)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 410 (push (computed d a b g) γ) := by
  subst g
  have f : Trace.fits (inputs d a b) :=
    ⟨by omega,by omega,(Reciprocal.pair_lt _ _).1,(Reciprocal.pair_lt _ _).2,trivial⟩
  have r := enter (P := P) (t := t) (R := R) (M := M) (N := N) written hs f req
  have r := r.segment hc 14 rfl (endpoints hg hd ⟨ha.1,by omega⟩ ⟨hb.1,by omega⟩)
  exact r.leave ⟨(ends_lt _ _ _ _).1,(ends_lt _ _ _ _).2,trivial⟩ hs outside

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Interval
