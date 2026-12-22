import PE.ExpLUT.Practical.IR.Validate

/-! Bundle validation and execution. Validation errors and legitimate sampler aborts have different values. -/
namespace ExpLUTIR
set_option autoImplicit false

abbrev Design := (s : Stage) → Body s

/-- Validate every stage even if a particular input would abort early. -/
def load (b : Bundle) : Option Design := do
  let a ← validate .setup b.setup
  let k ← validate .keyGen b.keyGen
  let e ← validate .enc b.enc
  let d ← validate .dec b.dec
  return fun
    | .setup => a
    | .keyGen => k
    | .enc => e
    | .dec => d

theorem load_program : load exportProgram = some program := by
  have ha := installed (canonical_iff.mpr rfl) .setup
  have hk := installed (canonical_iff.mpr rfl) .keyGen
  have he := installed (canonical_iff.mpr rfl) .enc
  have hd := installed (canonical_iff.mpr rfl) .dec
  simp only [Bundle.stage] at ha hk he hd
  simp only [load,ha,hk,he,hd,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  apply congrArg some
  funext s
  cases s <;> rfl

theorem loaded {b : Bundle} (h : canonical b) : load b = some program :=
  (canonical_iff.mp h).symm ▸ load_program

def importRun {m : Model} (exec : Interpreter m) (b : Bundle) (s : Stage)
    (v : m.Value s.input) : Option (Option (m.Value s.output)) :=
  (load b).map fun g => call (s:=s) exec (g s) v

theorem accepted {m : Model} (exec : Interpreter m) {b : Bundle} (h : canonical b)
    (s : Stage) (v : m.Value s.input) :
    importRun exec b s v = some (call (s:=s) exec (program s) v) := by
  rw [importRun, loaded h]
  rfl

end ExpLUTIR
