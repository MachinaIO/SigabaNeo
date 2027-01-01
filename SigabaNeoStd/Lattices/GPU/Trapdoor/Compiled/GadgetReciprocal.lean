import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetFloat
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetFrames

/-!
# Execution of the reciprocal block of the common draw
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Reciprocal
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

def high : LiftFix.Words := [(248,carry .rp),(250,carry .rm)]

def factors (a b : ℕ) : LiftFix.Words := (254,a)::(255,b)::high

def computed (a b : ℕ) : LiftFix.Words := [(268,(pair a b).1),(262,(pair a b).2)]

theorem reciprocals (ha : 0 < a ∧ a < 2^64) (hb : 0 < b ∧ b < 2^64) :
    Yields (block 300 13) (factors a b) (computed a b) := by
  have ar := words ha hb
  refine Yields.alu (ws := [b]) (v := fromWord .rm b)
    rfl rfl ar.second.down rfl ?_
  refine Yields.flt (ws := [carry .rm,fromWord .rm b])
    ar.second.lower rfl rfl rfl ?_
  refine Yields.alu (ws := [a]) (v := fromWord .rm a)
    rfl rfl ar.first.down rfl ?_
  refine Yields.flt (ws := [carry .rm,fromWord .rm a])
    ar.first.lower rfl rfl rfl ?_
  refine Yields.flt (ws := [wide .rm a,wide .rm b])
    ar.lowProduct rfl rfl rfl ?_
  refine Yields.alu (ws := [oneWord]) (v := oneWord)
    rfl rfl rfl rfl ?_
  refine Yields.flt (ws := [oneWord,product .rm a b])
    ar.upper rfl rfl rfl ?_
  refine Yields.alu (ws := [b]) (v := fromWord .rp b)
    rfl rfl ar.second.up rfl ?_
  refine Yields.flt (ws := [carry .rp,fromWord .rp b])
    ar.second.upper rfl rfl rfl ?_
  refine Yields.alu (ws := [a]) (v := fromWord .rp a)
    rfl rfl ar.first.up rfl ?_
  refine Yields.flt (ws := [carry .rp,fromWord .rp a])
    ar.first.upper rfl rfl rfl ?_
  refine Yields.flt (ws := [wide .rp a,wide .rp b])
    ar.highProduct rfl rfl rfl ?_
  refine Yields.flt (ws := [oneWord,product .rp a b])
    ar.lower rfl rfl rfl ?_
  exact ⟨_,rfl,rfl,rfl,trivial⟩

theorem fits (ha : a < 2^64) (hb : b < 2^64) : Trace.fits (factors a b) :=
  ⟨ha,hb,carry_lt _ ,carry_lt _,trivial⟩

theorem computed_fit (a b : ℕ) : Trace.fits (computed a b) :=
  ⟨(pair_lt _ _).1,(pair_lt _ _).2,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Reciprocal
