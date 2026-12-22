import PE.ExpLUT.Practical.IR.Cached

/-! Encoded execution after lowering column generation and both evaluation passes to the portable kernels. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Backend
open ExpLUTIR.Micro

variable (h : Eval.Two p) (c : Config p)

/-- The external form has no cache field. Reconstructing it on the
first call is extensionally identical to retaining it at issuance. -/
def run : (s : ExpLUTIR.Stage) → Value p s.input → List Bool → Option (Value p s.output)
  | .setup,x,w => call (s:=.setup) (interpret c w) (program .setup) x
  | .keyGen,((K,T),F),w => issue K F c w T (freeze h K F).1
  | .enc,x,w => call (s:=.enc) (interpret c w) (program .enc) x
  | .dec,((K,k,C),F),_ => openCipher h K F c k C (freeze h K F)

theorem run_eq : run h c = execute c := by
  funext s x w
  cases s with
  | setup | enc => rfl
  | keyGen => exact issue_eq h x.1.1 x.2 c w x.1.2
  | dec => exact open_eq h x.1.1 x.2 c x.1.2.1 x.1.2.2 w

def stage (s : ExpLUTIR.Stage) :=
  FinitePE.stage (inCodec c.fit s) (outCodec c.fit s) (c.bits s) (run h c s)

def core : Core p where
  setup := stage h c .setup
  keyGen := stage h c .keyGen
  enc := stage h c .enc
  dec := stage h c .dec
  deterministic := rfl

theorem core_eq : core h c = machine c := by
  unfold core stage
  rw [run_eq]
  rfl

theorem agrees : core h c = specification c := (core_eq h c).trans (machine_eq c)

theorem reads {text : String} (ok : supported text) (w : Core.Wiring) (t : List Bool) :
    sourceRun c text w t = some ((core h c).transcript w t) := by
  rw [core_eq,source_exact _ ok]

theorem fair (w : Core.Wiring) (hw : w.Valid (core h c)) :
    (BitString.uniformList (core h c).tapeLength).map (sourceRun c source w) =
      ((core h c).tmJoint w).map some := by
  rw [(core h c).tmJoint_tape w hw,PMF.map_comp]
  rw [funext (reads h c source_supported w)]
  rfl

theorem smallTwo : Eval.Two small := ⟨small_algOK,rfl⟩
theorem noisyTwo : Eval.Two smallNoisy := ⟨noisy_fits.alg,rfl⟩
theorem calendarTwo : Eval.Two calendar := ⟨calendar_algOK,rfl⟩
end Backend

end
end AdvancedEncryption.ExpLUT.Practical.IR
