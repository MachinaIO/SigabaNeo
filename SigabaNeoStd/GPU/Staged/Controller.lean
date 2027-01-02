import SigabaNeoStd.Circuit.Staged.Program
import SigabaNeoStd.GPU.Checked
import SigabaNeoStd.GPU.Family

/-! From component executions to the interaction of a submitted family.
Each internal command is replaced by a checked plan. Only an external
request can consume a reply. The final word, next draw, or next oracle
request is itself serialized by a registered device launch. -/

namespace SigabaNeo.Hardware.Staged
open SigabaNeo.Circuit SigabaNeo.Circuit.Staged Cslib
open SigabaNeo.Circuit.Direct.Compiler (SupportedProgram)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {images : List Artifact} {ops : Nat}

structure Entry (images : List Artifact) where
  component : Component
  execute : List Nat → Ports → List Bool → Checked images Ports
  correct : ∀ ps xs cs, (execute ps xs cs).value = component.meaning ps xs cs

structure Emitter (images : List Artifact) where
  emit : ∀ {ops : Nat}, Event ops → Checked images Nat
  correct : ∀ {ops : Nat} (e : Event ops), (emit e).value = eventCode e
  active : ∀ {ops : Nat} (e : Event ops), 0 < (emit e).plan.count (fun _ => 1)

structure Service (images : List Artifact) where
  entries : List (Entry images)
  emitter : Emitter images

namespace Service

variable (d : Service images)

def find (name : String) :=
  d.entries.find? (fun e => e.component.name == name)

def library : Library := fun name =>
  (d.find name).map (fun e => e.component.meaning)

def invoke (j : Job) : Checked images Ports :=
  match d.find j.name with
  | some e => e.execute j.args j.input j.coins
  | none => .pure []

theorem value_invoke (j : Job) : (d.invoke j).value = Job.result d.library j := by
  simp only [invoke,Job.result,library]
  cases d.find j.name with
  | none => exact Checked.value_pure _
  | some e => exact e.correct _ _ _

/-- Traverse a command stream once, using the device reply for every
continuation. Random draws and oracle replies remain explicit effects. -/
def run {M : Type → Type} [Monad M] (bus : Transport M)
    (drawBits : Nat → M (List Bool)) (replyTo : (q : Query ops) → M (Answer ops q))
    {α : Type} (p : Packed ops α) : M α :=
  OracleComp.interpret (OracleComp.sumHandler (spec₁ := TapeRequest) (spec₂ := Actions ops)
    drawBits (OracleComp.sumHandler (spec₁ := Response) (spec₂ := Answer ops)
      (fun j => (d.invoke j).run bus) replyTo)) p

/-- Check the length before a tape can be used by any continuation. -/
def runIO (bus : Transport IO) (drawBits : Nat → IO (List Bool))
    (replyTo : (q : Query ops) → IO (Answer ops q)) {α : Type} (p : Packed ops α) : IO α :=
  d.run bus (fun n => do
    let bits ← drawBits n
    unless bits.length = n do
      throw (IO.userError s!"expected {n} random bits, received {bits.length}")
    pure bits) replyTo p

theorem run_model {α : Type} (p : Packed ops α) :
    d.run (.model (ProbOracleComp (Program.Spec ops)))
      (fun n => ProbOracleComp.sample (Program.coins n)) OracleComp.query p =
      erase d.library (expandDraws p) := by
  have eq (j : Job) : (d.invoke j).run (.model (ProbOracleComp (Program.Spec ops))) =
      pure (Job.result d.library j) := by
    rw [Checked.agreement,← d.value_invoke]; rfl
  simp only [run,eq,erase,expandDraws,OracleComp.interpret_interpret,
    OracleComp.interpret_sumHandler,OracleComp.interpret_sumHandler_liftRight,
    OracleComp.interpret_query,OracleComp.interpret_query_eq_self]

/-- Resume the staged program up to the next event. For a supplied stream of
replies this consumes the entire prefix within a single traversal. -/
def dispatch : Commands ops (List Bool) → List (List Bool) → Checked images Nat
  | .pure y, _ => d.emitter.emit (.inl y : Event ops)
  | .liftBind (.inl j) k, bs => (d.invoke j).bind fun out => dispatch (k out) bs
  | .liftBind (.inr q) _, [] => d.emitter.emit (.inr q)
  | .liftBind (.inr q) k, b :: bs => dispatch (k (answer q b)) bs

theorem result (p : Commands ops (List Bool)) (bs : List (List Bool)) :
    (d.dispatch p bs).value = eventCode (next (erase d.library p) bs) ∧
      0 < (d.dispatch p bs).plan.count (fun _ => 1) := by
  induction p generalizing bs with
  | pure y => exact ⟨d.emitter.correct _,d.emitter.active _⟩
  | liftBind cmd k ih =>
    cases cmd with
    | inl j =>
      rw [dispatch,Checked.value_bind,Checked.count_bind,value_invoke]
      have r := ih (Job.result d.library j) bs
      exact ⟨r.1,Nat.add_pos_right _ r.2⟩
    | inr q =>
      cases bs with
      | nil => exact ⟨d.emitter.correct _,d.emitter.active _⟩
      | cons b bs => exact ih (answer q b) bs

noncomputable section

variable (p : Program ops)

def online (x : List Bool) : Process ops :=
  d.run (.model _) (fun n => ProbOracleComp.sample (Program.coins n)) OracleComp.query (interact p x)

theorem online_correct (covered : SupportedProgram p.circuit (Handles d.library)) (x : List Bool) :
    d.online p x = p.runOracle x := by
  rw [online,run_model,erase_interact _ _ covered]

def respond (xs : List (List Bool)) : Checked images Nat :=
  d.dispatch (expandDraws (interact p (xs.headD []))) xs.tail

theorem response (covered : SupportedProgram p.circuit (Handles d.library))
    (xs : List (List Bool)) :
    (d.respond p xs).value = eventCode (next (p.runOracle (xs.headD [])) xs.tail) := by
  rw [respond,(d.result _ _).1,erase_interact _ _ covered]

/-- Execute a reply directly from its variable-length history. This form
returns the exact event code at its natural width. -/
theorem response_execution (covered : SupportedProgram p.circuit (Handles d.library))
    (xs : List (List Bool)) :
    (d.respond p xs).plan.Executes (eventCode (next (p.runOracle (xs.headD [])) xs.tail)) := by
  rw [← d.response p covered xs]
  exact LaunchPlan.executes _

def backend : Hardware.Driver ops where
  respond xs := (d.respond p xs).plan
  online := d.online p

variable {P : Primitive} {R : Registry}

def family (u : SigabaNeo.Submission P R) : GrowingBackend u.oracle.ops :=
  fun κ name => d.backend (ops := u.oracle.ops) ⟨u.circuit,name,κ⟩

theorem correct (u : SigabaNeo.Submission P R) (realized : u.Realized)
    (covered : SupportedProgram u.circuit (Handles d.library)) :
    GrowingCorrect u (d.family u) images := by
  refine ⟨realized,fun κ name => ?_⟩
  let v : Program u.oracle.ops := ⟨u.circuit,name,κ⟩
  have eq : (u.network κ name).interact v = v.runOracle := realized κ name
  dsimp only [family,backend]
  rw [eq]
  refine ⟨fun xs => ?_,funext (d.online_correct v covered)⟩
  exact ⟨d.response v covered xs,(d.result _ _).2,Checked.registered _⟩

end
end Service
end SigabaNeo.Hardware.Staged
