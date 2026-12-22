import PE.ExpLUT.Practical.IR.Artifact
import PE.ExpLUT.Practical.IR.Ownership

/-! The file's transcript and law are unchanged with a separate masked tape at every node. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

open ExpLUTIR (source source_supported)
def privateStage (c : Config p) (d : Design) (s : ExpLUTIR.Stage) :=
  FinitePE.stage (inCodec c.fit s) (outCodec c.fit s) (c.bits s) fun x w =>
    call (s:=s) (fun o => interpret c (isolate c w o) o) (d s) x

theorem privateStage_eq (c : Config p) (d : Design) (s : ExpLUTIR.Stage) :
    privateStage c d s = compileStage c d s := by
  have e := funext fun x => funext fun w => masked c d s x w
  unfold privateStage
  rw [e]
  rfl

def isolatedCore (c : Config p) (d : Design) : Core p where
  setup := privateStage c d .setup
  keyGen := privateStage c d .keyGen
  enc := privateStage c d .enc
  dec := privateStage c d .dec
  deterministic := rfl

theorem isolated_eq (c : Config p) (d : Design) : isolatedCore c d = link c d := by
  unfold isolatedCore
  simp only [privateStage_eq]
  rfl

theorem isolated_file (c : Config p) :
    (readText source).map (isolatedCore c) = some (machine c) := by
  rw [source_loaded,Option.map_some,isolated_eq,link_eq]

theorem isolated_execution (c : Config p) (w : Core.Wiring) (t : List Bool) :
    sourceRun c source w t = some ((isolatedCore c program).transcript w t) := by
  rw [source_exact c source_supported,isolated_eq,link_eq]

theorem isolated_law (c : Config p) (w : Core.Wiring) (h : w.Valid (machine c)) :
    (BitString.uniformList (machine c).tapeLength).map (sourceRun c source w) =
      ((isolatedCore c program).tmJoint w).map some := by
  rw [isolated_eq,link_eq,(machine c).tmJoint_tape w h,PMF.map_comp]
  rw [funext (source_exact c source_supported w)]
  rfl

/-- An execution that aborts retains the failing draw site but never
executes a later operation. This bound applies to every supplied tape. -/
theorem no_retry_alias (c : Config p) (s : ExpLUTIR.Stage) (x : Value p s.input) (w : List Bool) :
    (((program s).trace (interpret c w) (Env.one x)).1.filter (fun o => o.owner.isSome)).Nodup :=
  trace_draws (validates s) (interpret c w) x

end
end AdvancedEncryption.ExpLUT.Practical.IR
