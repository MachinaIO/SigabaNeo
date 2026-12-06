import SigabaNeoStd.Machines.Prog.FramePreserves
import PE.Impl.RingBTVW.Prog.WfRCert
import SigabaNeoStd.Machines.Prog.FirstRoundLower

/-! The counted register loop writes the unary bundle length to FOUT, which the second
register run preserves. The final key sum scans this tape inside its nested loops. -/
namespace AdvancedEncryption.RingBTVW.Family.Register
open SigabaNeo.Tape AdvancedEncryption.RingBTVW.Prog.WB2 SigabaNeo.Tape.ValVM
open SigabaNeo.Tape.Prog.FirstRound

def bundleSeed (i : Fin 256) : ℕ := if i = mw TSl then 23 else if i = mw GCNT then 1 else 0
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem run_bundle_degree : 23 ≤ (XProg.FirstRound.analyzeRounds true 6 runTR bundleSeed).2 (mw FOUT) := by decide +kernel

theorem keeps_bundle : runGR.Preserves (mw FOUT) :=
  XProg.keeps_spec _ _ (by decide +kernel)

def sumInput (i : Fin 94) : ℕ :=
  match i.val with
  | 1 => 23
  | 3 | 6 | 7 | 8 => 3
  | 4 => 5 | 5 | 9 => 7 | 10 => 9 | 11 => 11
  | 12 => 7 | 13 => 15 | 14 => 13 | 15 => 9 | 16 | 89 => 15 | 17 | 90 => 9 | 87 | 88 => 1
  | _ => 0
set_option maxRecDepth 150000
set_option maxHeartbeats 100000000
theorem sum_degree_lower : 53 ≤ (analyzeAt 1 SigabaNeo.Tape.Prog.simKeyP sumInput).1 := by decide +kernel

end AdvancedEncryption.RingBTVW.Family.Register
