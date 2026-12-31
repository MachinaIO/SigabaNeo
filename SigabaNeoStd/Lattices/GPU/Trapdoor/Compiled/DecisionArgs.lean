import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SharedLaunch

/-!
# Pointer parameters of the two decision kernels
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def decisionArg (first : Bool) (i : ℕ) :=
  "_ZN6sigaba4mp1215decision_kernelILb" ++ (if first then "1" else "0") ++
  "EEEvPKNS0_3KeyEPNS0_8ProposalEPNS0_4WorkEPKmj_param_" ++ toString i

def decisionVars (first : Bool) :=
  [param (decisionArg first 0) 0,param (decisionArg first 1) 1,
   param (decisionArg first 2) 2,param (decisionArg first 3) 3,
   ⟨decisionArg first 4,.param,1310720,4,4,[]⟩]

def bufferAt (key draw work coins : Buffer) : ℕ → Buffer
  | 0 => key
  | 1 => draw
  | 2 => work
  | _ => coins

theorem decisionPointer {d : KDecoded} {first : Bool} {args : List ℕ} {heap : List Alloc}
    {p : Buffer} {i : ℕ} (t : Threads 1 1) (hi : i < 4) (hd : p.addr < 2^64)
    (vars : (d.vars 0).vars.filter (·.space == .param) = decisionVars first)
    (find : ((d.params.zip args).find? (·.1.name == decisionArg first i)).map Prod.snd = some p.addr) :
    Param 1 1 d args heap t argsOnly (262144*(i+1)) p.addr := by
  refine pointer t hd (fun _ _ => trivial) find ?_
  intro j al hj hp hj'
  unfold Vars.locate
  rw [vars]
  interval_cases i <;> simp [decisionVars,param,hp,hj',List.findSome?_cons] <;>
    split_ifs <;> first | rfl | omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
