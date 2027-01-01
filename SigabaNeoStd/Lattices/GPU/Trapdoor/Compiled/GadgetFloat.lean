import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetBlocks
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetIntervalModel

/-!
# Checking floating-point operands in an ALU block
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.LiftFix
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open SigabaNeo.Lattices.GPU.Trapdoor.Double
open Compiled.Sum.DecisionFirst.FP (Exact alu_defined)

variable {ρ σ : Words} {is : List PInstr} {dst : Reg} {args : List (Src Reg)}
    {ws : List ℕ} {v : ℕ}

theorem Yields.alu {o : AluOp}
    (read : operands ρ args = some ws) (arity : args.length = o.arity)
    (defined : o.unspec ws = none) (value : o.apply ws = v)
    (rest : Yields is ((dst,v)::ρ) σ) :
    Yields ((none,.alu o dst args)::is) ρ σ := by
  obtain ⟨τ,h,c⟩ := rest
  refine ⟨τ,?_,c⟩
  simp only [exec,read,Option.bind_some,arity,beq_self_eq_true,defined,
    Option.isNone_none,Bool.and_self,Bool.cond_true,value]
  exact h

theorem Yields.flt {o : Lachesis.Float.Arith} {m : Lachesis.Float.Mode} (h : Exact v)
    (read : operands ρ args = some ws) (arity : args.length = (PTX.alu o m).arity)
    (value : (PTX.alu o m).apply ws = v)
    (rest : Yields is ((dst,v)::ρ) σ) :
    Yields ((none,.alu (PTX.alu o m) dst args)::is) ρ σ := by
  obtain ⟨_,_,rep⟩ := h
  exact Yields.alu read arity (alu_defined (value ▸ rep)) value rest

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.LiftFix
