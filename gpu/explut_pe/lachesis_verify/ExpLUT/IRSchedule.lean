import ExpLUT.DenseChecked
import ExpLUT.IRBranch
import PE.ExpLUT.Practical.IR.Artifact

/-! Schedule lowering for the padded dense implementation. Host operations
prepare blocks of input bytes, and the projections below place fused GPU
operations at the point where their operands have been produced. -/
namespace ExpLUT
open LachesisReplayLink ExpLUT.Dense
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def irStage : Stage → ExpLUTIR.Stage
  | .setup => .setup
  | .keyGen => .keyGen
  | .enc => .enc
  | .dec => .dec

/-- This backend has one grouped transfer for each of Setup, KeyGen
and Enc. Dec reads the EvalPK rows cached by KeyGen. The per-step
switch, decomposition, product, helper and LUT jobs are never elided. -/
def irActions (p : Shape) (s : Stage) (o : ExpLUTIR.Op) : List Action :=
  let tau := 3*p.limbs
  match s, o with
  | .setup, .trap => [.host .setupPrepare]
  | .setup, .lift => [.grid .setup (p.rows+tau)]
  | .setup, .publicKey => [.host .setupFinish]
  | .keyGen, .evalPK => (List.range p.steps).flatMap (fun t => irSteps tau false t 0)
  | .keyGen, .extension => [.host .keyPrepare]
  | .keyGen, .targets => [.grid .factor 16, .host .checkFactor, .grid .keyGen 4]
  | .keyGen, .samplePre => [.grid .sample 4]
  | .keyGen, .cutoff => [.host .checkSample]
  | .enc, .ternary => [.host .encPrepare]
  | .enc, .encrypt => [.grid .enc (p.rows+tau)]
  | .enc, .companion => [.grid .companion (4*(2*tau)*tau*2)]
  | .dec, .evalCT => [.host .initCT] ++ (List.range p.steps).flatMap (fun t => irSteps tau true t 0)
  | .dec, .inner => [.grid .dec 4]
  | .dec, .decode => [.grid .decode 1]
  | _, _ => []

def irLaunches (p : Shape) (s : Stage) (g : ExpLUTIR.Design) :=
  (g (irStage s)).ops.flatMap (irActions p s)

theorem ir_launches (p : Shape) (s : Stage) :
    irLaunches p s ExpLUTIR.program = graph p s := by
  cases s <;> simp [irLaunches,irStage,ExpLUTIR.program,ExpLUTIR.Graph.ops,
    ExpLUTIR.setup,ExpLUTIR.keyGen,ExpLUTIR.enc,ExpLUTIR.dec,irActions,ir_steps,graph]

def irJobs (p : Shape) (g : ExpLUTIR.Design) : List Job :=
  [Stage.setup,.keyGen,.enc,.dec].flatMap fun s =>
    (irLaunches p s g).map (s,·)

theorem ir_jobs (p : Shape) : irJobs p ExpLUTIR.program = jobs p := by
  simp [irJobs,ir_launches,jobs,stageJobs,List.append_assoc]

/-- Decode is run by the dedicated publication checker. -/
def irPlan (s : Shape) (text : String) : Option (List Job) := do
  let b ← ExpLUTIR.parseText text
  guard (ExpLUTIR.canonical b)
  let g ← ExpLUTIR.load b
  return (irJobs s g).dropLast

theorem ir_plan (s : Shape) {src : String} (h : ExpLUTIR.supported src) :
    irPlan s src = some (beforeDecode s) := by
  rw [irPlan,(ExpLUTIR.supports_iff _).mp h]
  have h' := ExpLUTIR.canonical_iff.mpr (rfl : ExpLUTIR.exportProgram = _)
  simp [h',guard,ExpLUTIR.load_program,ir_jobs,dense_split]

theorem ir_reject (s : Shape) {src : String} (h : ¬ExpLUTIR.supported src) :
    irPlan s src = none := by
  rw [ExpLUTIR.supports_iff] at h
  cases he : ExpLUTIR.parseText src with
  | none => simp [irPlan,he]
  | some b =>
    have bad : ¬ExpLUTIR.canonical b := fun hb => h (by rw [he,ExpLUTIR.canonical_iff.mp hb])
    simp [irPlan,he,guard,bad]

def irPrefix (text : String) (p : Plan) (s : Shape) : Option Memory := do
  let js ← irPlan s text
  guard ((← readNat (Replay.snapshot p.heap {}) p.key 4) == s.steps)
  let m ← js.foldlM (Checked.job p s) {}
  guard (Replay.rowsReady p.heap m (16*s.limbs) (phaseBase p.toLayout s m))
  return m

def irRun (text : String) (p : Plan) (s : Shape) (d : Lachesis.Front.KDecoded) :
    Option (Memory × Memory) := do
  let m ← irPrefix text p s
  let b := Checked.decoderBatch p s m d
  guard (b.accepted p.heap)
  let n ← Checked.decoder b p.heap m
  return (m,n)

theorem ir_run (text : String) (p : Plan) (s : Shape) (d : Lachesis.Front.KDecoded) :
    irRun text p s d =
      if ExpLUTIR.supported text then Checked.run p s d else none := by
  split
  next h => rw [irRun,irPrefix,ir_plan s h]; rfl
  next h => rw [irRun,irPrefix,ir_reject s h]; rfl

theorem ir_execution {text : String} {p : Plan} {s : Shape} {d : Lachesis.Front.KDecoded} {m n : Memory}
    (exec : irRun text p s d = some (m,n)) :
    ExpLUTIR.readText text = some ExpLUTIR.program ∧ Checked.run p s d = some (m,n) := by
  rw [ir_run] at exec
  split at exec
  next h => exact ⟨ExpLUTIR.recognized h,exec⟩
  next => contradiction

theorem ir_history {text : String} {p : Dense.Plan} {s : Shape} {d : Lachesis.Front.KDecoded} {m n : Memory}
    (profile : s.dense) (pass : irRun text p s d = some (m,n)) :
    let b := Checked.decoderBatch p s m d
    Dense.executePrefix p s = some m ∧ (b.launch p.heap).Admits d ∧
    Replay.serial b p.heap b.order m = .ok n ∧
    SafeSteps p s (Dense.beforeDecode s) {} m ∧ Result b p.heap single m n ∧
    ∀ (orders : Dense.Orders) (last : List Nat), b.order.Perm last →
      ∃ x y, Dense.Permuted p s orders (Dense.beforeDecode s) {} x ∧
        Dense.phase p.toLayout s x = Dense.phase p.toLayout s m ∧
        Replay.Published (Checked.decoderBatch p s x d) p.heap last x y ∧
        rep x = rep m ∧ rep y = rep n ∧
        Replay.stored p.heap y = Replay.stored p.heap n ∧
        Replay.snapshot p.heap y = Replay.snapshot p.heap n := by

  exact checked_full profile (ir_execution pass).2

theorem ir_artifact (p : Plan) (s : Shape) (d : Lachesis.Front.KDecoded) :
    irRun ExpLUTIR.source p s d = Checked.run p s d := by
  rw [ir_run,ite_eq_left ExpLUTIR.source_supported]

#print axioms ir_artifact
#print axioms ir_launches
#print axioms ir_jobs
#print axioms ir_plan
#print axioms ir_reject
#print axioms ir_run
#print axioms ir_execution
#print axioms ir_history
end ExpLUT
