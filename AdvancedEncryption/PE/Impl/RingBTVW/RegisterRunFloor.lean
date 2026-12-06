import PE.Impl.RingBTVW.Prog.WfRCert
import SigabaNeoStd.Machines.Prog.FirstRoundLower

/-! A first-round certificate for the nested copy loops of the register evaluator. -/
namespace AdvancedEncryption.RingBTVW.Family.Register
open SigabaNeo.Tape AdvancedEncryption.RingBTVW.Prog.WB2

def vmEntry (i : Fin 256) : ℕ :=
  match i.val with
  | 145 | 189 => 3
  | 160 | 235 => 1
  | 187 => 21
  | 225 => 5
  | 231 => 23
  | _ => 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem vm_nested_literal : 51 ≤ (XProg.FirstRound.analyzeWithin 6 runTR vmEntry).1 := by decide +kernel

end AdvancedEncryption.RingBTVW.Family.Register
