import PE.ExpLUT.Practical.IR.Bundle
import PE.ExpLUT.Practical.IR.Packed

/-! Link validated stage graphs through the actual fixed-length input codecs, including malformed-input and abort behavior. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

def compileStage (c : Config p) (d : Design) (s : ExpLUTIR.Stage) :=
  FinitePE.stage (inCodec c.fit s) (outCodec c.fit s) (c.bits s)
    fun x w => call (s:=s) (interpret c w) (d s) x

/-- The type of every entry point is fixed by the linked stages.
In particular the encryption input has no trapdoor component. -/
def link (c : Config p) (d : Design) : Core p where
  setup := compileStage c d .setup
  keyGen := compileStage c d .keyGen
  enc := compileStage c d .enc
  dec := compileStage c d .dec
  deterministic := rfl

def readCore (c : Config p) (x : Bundle) := (load x).map (link c)

theorem link_eq (c : Config p) : link c program = machine c := rfl

theorem read_eq (c : Config p) {x : Bundle} (hx : canonical x) :
    readCore c x = some (machine c) := by
  rw [readCore,loaded hx]
  rfl

/-- Compare the observable four-stage result, including aborts.
A malformed external graph is rejected before consulting any tape. -/
def run (c : Config p) (x : Bundle) (w : Core.Wiring) (t : List Bool) :=
  (readCore c x).map fun C => C.transcript w t

theorem run_eq (c : Config p) {x : Bundle} (hx : canonical x) (w : Core.Wiring) (t : List Bool) :
    run c x w t = some ((machine c).transcript w t) := by
  rw [run, read_eq c hx]
  rfl

theorem rejected (c : Config p) {x : Bundle} (hx : load x = none) (w : Core.Wiring) (t : List Bool) :
    run c x w t = none := by rw [run,readCore,hx]; rfl

open Cslib.Probability
theorem law (c : Config p) {x : Bundle} (hx : canonical x)
    (w : Core.Wiring) (h : w.Valid (machine c)) :
    (BitString.uniformList (machine c).tapeLength).map (run c x w) =
      ((machine c).tmJoint w).map some := by
  rw [(machine c).tmJoint_tape w h,PMF.map_comp]
  rw [funext (run_eq c hx w)]
  rfl

end
end AdvancedEncryption.ExpLUT.Practical.IR
