import PE.ExpLUT.Practical.IR.Setup
import PE.ExpLUT.Practical.IR.Encryption
import PE.ExpLUT.Practical.IR.Residual
import PE.ExpLUT.Practical.IR.Key

/-! Interpret each graph node on the assigned stage tape. A failed node leaves no stage output. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

def interpret (c : Config p) (w : List Bool) : Interpreter (concrete p)
  | .trap, _ => trapDraw p w
  | .left, _ => leftDraw p w
  | .lift, x => anchorDraw w x.1 x.2
  | .message, _ => messageDraw p w
  | .initial, _ => initialDraw p w
  | .helpers, _ => helperDraw p w
  | .top, _ => topDraw p w
  | .compact, _ => compactDraw p w
  | .publicKey, x => some x
  | .admission, T => if c.allow T then some () else none
  | .evalPK, x => some (evalPublic x.1 x.2)
  | .extension, _ => (banks p c.sampling w).1
  | .targets, x => some (residuals x.1.1 x.1.2 x.2.1 x.2.2)
  | .samplePre, x => sampleFamily c w x
  | .cutoff, x => checkedKey x.1 x.2
  | .ternary, _ => secretDraw p w
  | .errA, _ => gather fun i : Fin p.mB => errorAt p w p.Q i.val
  | .errMsg, _ => errorAt p w p.q p.mB
  | .errInit, _ => errorsAt p w p.q (p.mB+1) (m p)
  | .errH, _ => errorsAt p w p.q (helpersStart p) (helpers p)
  | .errTop, _ => errorsAt p w p.q (helpersStart p+helpers p) (p.ell*m p)
  | .errCompact, _ => errorsAt p w p.Q (helpersStart p+helpers p+p.ell*m p) (companions p)
  | .encrypt, x => some (baseCipher x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
  | .companion, x => some (attach x.1 x.2.1 x.2.2)
  | .evalCT, x => some (evaluate x.1 x.2.1 x.2.2).2
  | .extendCT, x => some (expanded x.1 x.2.1 x.2.2.1 x.2.2.2)
  | .inner, x => some (innerProduct x.1 x.2.1 x.2.2.1 x.2.2.2)
  | .decode, x => some (roundBit c.fit x)

def execute (c : Config p) (s : ExpLUTIR.Stage) (x : Value p s.input) (w : List Bool) :
    Option (Value p s.output) :=
  call (s:=s) (interpret c w) (program s) x

end
end AdvancedEncryption.ExpLUT.Practical.IR
