import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Source
import SigabaNeoStd.GPU.PTX.DecodeCallsGen

/-! Checked decoding of the runtime `gadget` entry in `mp12.cu`. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

def GadgetText : String :=
  ptx_entry "_ZN6sigaba4mp1213gadget_kernelENS0_5ShapeENS0_5TowerEPKNS0_8ProposalEPKmS7_PNS0_4WorkEPNS0_6OutputE" from mp12_source

def gadgetArt : Artifact :=
  ⟨"_ZN6sigaba4mp1213gadget_kernelENS0_5ShapeENS0_5TowerEPKNS0_8ProposalEPKmS7_PNS0_4WorkEPNS0_6OutputE",
    GadgetText.toUTF8⟩

certify_ptx_calls gadget from GadgetText
  entry "_ZN6sigaba4mp1213gadget_kernelENS0_5ShapeENS0_5TowerEPKNS0_8ProposalEPKmS7_PNS0_4WorkEPNS0_6OutputE"
  stage "defs" 5

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
