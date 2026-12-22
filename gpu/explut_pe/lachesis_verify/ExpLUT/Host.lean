import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Single-stream dispatch with separate host and device buffers.
    A stage is a supplied device transformer on encoded arguments and logical coins.
    The scheduler does not assume in-place access, implicit synchronization, or
    that a device transformer already implements any particular specification. -/
namespace ExpLUT

abbrev Encoded := List Bool
abbrev StageFn := Encoded → Encoded → Encoded
inductive Stage where
  | setup | keyGen | enc | dec

abbrev Device := Stage → StageFn

inductive Command where
  | read (input coins : Encoded)
  | copyToDevice
  | launch (s : Stage)
  | wait
  | copyToHost
  | write

/-- Linear ownership of input and output buffers. A pending launch retains a snapshot
    of both input buffers. A readback before its wait is a schedule error. -/
inductive Buffers where
  | idle
  | hostInput (x coins : Encoded)
  | deviceInput (x coins : Encoded)
  | pending (s : Stage) (x coins : Encoded)
  | deviceResult (y : Encoded)
  | hostResult (y : Encoded)
  | written (y : Encoded)

def issue (gpu : Device) : Buffers → Command → Option Buffers
  | .idle, .read x coins => some (.hostInput x coins)
  | .hostInput x coins, .copyToDevice => some (.deviceInput x coins)
  | .deviceInput x coins, .launch s => some (.pending s x coins)
  | .pending s x coins, .wait => some (.deviceResult (gpu s x coins))
  | .deviceResult y, .copyToHost => some (.hostResult y)
  | .hostResult y, .write => some (.written y)
  | _, _ => none

def runSchedule (gpu : Device) (cs : List Command) : Option Encoded :=
  match cs.foldlM (issue gpu) .idle with
  | some (.written y) => some y
  | _ => none

def schedule (s : Stage) (x coins : Encoded) : List Command :=
  [.read x coins, .copyToDevice, .launch s, .wait, .copyToHost, .write]

def dispatch (gpu : Device) (s : Stage) (x coins : Encoded) :=
  runSchedule gpu (schedule s x coins)

theorem dispatch_eq (gpu : Device) (s : Stage) (x coins : Encoded) :
    dispatch gpu s x coins = some (gpu s x coins) := by rfl

theorem readback_before_wait (gpu : Device) (s : Stage) (x coins : Encoded)
    (tail : List Command) :
    runSchedule gpu (.read x coins :: .copyToDevice :: .launch s :: .copyToHost :: tail) =
      none := by rfl

/-- A packetizer constructs the input of each dependent call from previous outputs.
    Its free variables include the predicate, attribute and message. -/
structure Inputs where
  setup : Encoded
  keyGen : Encoded → Encoded
  enc : Encoded → Encoded
  dec : Encoded → Encoded → Encoded → Encoded

structure Coins where
  setup : Encoded
  keyGen : Encoded
  enc : Encoded

structure Transcript where
  setup : Encoded
  keyGen : Encoded
  enc : Encoded
  dec : Encoded

def protocol (spec : Device) (i : Inputs) (r : Coins) : Transcript :=
  let p := spec .setup i.setup r.setup
  let k := spec .keyGen (i.keyGen p) r.keyGen
  let c := spec .enc (i.enc p) r.enc
  ⟨p, k, c, spec .dec (i.dec p k c) []⟩

def execute (gpu : Device) (i : Inputs) (r : Coins) : Option Transcript := do
  let p ← dispatch gpu .setup i.setup r.setup
  let k ← dispatch gpu .keyGen (i.keyGen p) r.keyGen
  let c ← dispatch gpu .enc (i.enc p) r.enc
  let b ← dispatch gpu .dec (i.dec p k c) []
  return ⟨p, k, c, b⟩

/-- Only calls on the reachable encodings must refine the spec. -/
def CallsAgree (gpu spec : Device) (i : Inputs) (r t : Coins) : Prop :=
  let out := protocol spec i t
  gpu .setup i.setup r.setup = out.setup ∧
  gpu .keyGen (i.keyGen out.setup) r.keyGen = out.keyGen ∧
  gpu .enc (i.enc out.setup) r.enc = out.enc ∧
  gpu .dec (i.dec out.setup out.keyGen out.enc) [] = out.dec

theorem execute_eq {gpu spec : Device} {i : Inputs} {r t : Coins}
    (h : CallsAgree gpu spec i r t) :
    execute gpu i r = some (protocol spec i t) := by
  obtain ⟨hs, hk, he, hd⟩ := h
  change some (protocol gpu i r) = _
  unfold protocol
  dsimp only
  rw [hs, hk, he, hd]
  rfl

/-- Exact law of the complete four-stage transcript for a tape coupling.
    The two proof obligations are preservation of the joint coin law and
    pointwise refinement of the reachable kernel calls. -/
theorem execute_law {gpu spec : Device} {i : Inputs} (source target : PMF Coins)
    (perm : Coins → Coins) (hp : source.map perm = target)
    (h : ∀ r, CallsAgree gpu spec i r (perm r)) :
    source.map (execute gpu i) =
      target.map (fun t => some (protocol spec i t)) := by
  rw [← hp, PMF.map_comp]
  exact congrArg (fun f => source.map f) (funext fun r => execute_eq (h r))

#print axioms dispatch_eq
#print axioms readback_before_wait
#print axioms execute_eq
#print axioms execute_law
end ExpLUT
