import ExpLUT.Host

/-! The successful launch order in explut_pe_core.cuh. Jobs carry a logical
    thread count. Managed-memory loads, stores, allocation and rejection
    checks inside a job remain obligations on the supplied backend. -/
namespace ExpLUT

structure Shape where
  limbs : Nat
  rows : Nat
  steps : Nat

inductive Work where
  | setup | enc | companion | factor | keyGen | sample | dec | decode
  | switch (step edge : Nat)
  | digits (step edge : Nat)
  | mul (step edge : Nat)
  | product (step edge : Nat)
  | helper (step edge : Nat)
  | lut (step : Nat)
  /-- Separately compiled scalar probe, outside the production graph. -/
  | autProbe (out src slot k bits : Nat)

inductive HostWork where
  | setupPrepare | setupFinish | encPrepare | keyPrepare
  | checkFactor | checkSample | initCT | saveBranch (step : Nat)

inductive Action where
  | host (op : HostWork)
  | grid (op : Work) (threads : Nat)

def evalStep (tau : Nat) (online : Bool) (t : Nat) : List Action :=
  let j := 2*tau
  let n := if online then j else 2*j
  (List.range 4).flatMap (fun e =>
    [.grid (.switch t e) n, .grid (.digits t e) (tau*j), .grid (.mul t e) (n*tau),
      .grid (.product t e) n] ++
    (if e = 0 then (if online then [] else [.host (.saveBranch t)])
     else [.grid (.helper t e) n])) ++ [.grid (.lut t) n]

def graph (p : Shape) (s : Stage) : List Action :=
  let tau := 3*p.limbs
  let a := p.rows+tau
  match s with
  | .setup => [.host .setupPrepare, .grid .setup a, .host .setupFinish]
  | .keyGen => (List.range p.steps).flatMap (evalStep tau false) ++
      [.host .keyPrepare, .grid .factor 16, .host .checkFactor, .grid .keyGen 4,
       .grid .sample 4, .host .checkSample]
  | .enc => [.host .encPrepare, .grid .enc a, .grid .companion (4*(2*tau)*tau*2)]
  | .dec => [.host .initCT] ++ (List.range p.steps).flatMap (evalStep tau true) ++
      [.grid .dec 4, .grid .decode 1]

inductive Event where
  | cpu (op : HostWork)
  | launch (op : Work) (threads : Nat)
  | wait

def emit : Action → List Event
  | .host op => [.cpu op]
  | .grid op n => [.launch op n, .wait]

inductive Stream (M : Type) where
  | ready (m : M)
  | pending (m : M) (op : Work) (threads : Nat)

structure Backend (M : Type) where
  read : Stage → Encoded → Encoded → M
  run : M → Action → M
  write : Stage → M → Encoded

variable {M S : Type}

def advanceWith (run : M → Action → M) : Stream M → Event → Option (Stream M)
  | .ready m, .cpu op => some (.ready (run m (.host op)))
  | .ready m, .launch op n => some (.pending m op n)
  | .pending m op n, .wait => some (.ready (run m (.grid op n)))
  | _, _ => none

theorem serial_effect (run : M → Action → M) (jobs : List Action) (m : M) :
    (jobs.flatMap emit).foldlM (advanceWith run) (.ready m) =
      some (.ready (jobs.foldl run m)) := by
  induction jobs generalizing m with
  | nil => rfl
  | cons a jobs ih =>
    cases a with
    | host op => exact ih (run m (.host op))
    | grid op n => exact ih (run m (.grid op n))

def advance (b : Backend M) := advanceWith b.run

theorem graph_serial (b : Backend M) (jobs : List Action) (m : M) :
    (jobs.flatMap emit).foldlM (advance b) (.ready m) =
      some (.ready (jobs.foldl b.run m)) := serial_effect b.run jobs m

/-- The return value on a malformed event list is unreachable by graph_serial. -/
def launchDevice (p : Shape) (b : Backend M) : Device := fun s x tape =>
  match ((graph p s).flatMap emit).foldlM (advance b) (.ready (b.read s x tape)) with
  | some (.ready m) => b.write s m
  | _ => []

def referenceDevice (p : Shape) (b : Backend S) : Device := fun s x tape =>
  b.write s ((graph p s).foldl b.run (b.read s x tape))

/-- A per-action memory simulation suffices, with no equality of physical
    and logical intermediate buffers required. -/
structure Simulation (b : Backend M) (ref : Backend S) (rel : M → S → Prop) : Prop where
  read : ∀ s x t, rel (b.read s x t) (ref.read s x t)
  run : ∀ m n a, rel m n → rel (b.run m a) (ref.run n a)
  write : ∀ s m n, rel m n → b.write s m = ref.write s n

theorem graph_refines (p : Shape) {b : Backend M} {ref : Backend S} {rel : M → S → Prop}
    (h : Simulation b ref rel) : launchDevice p b = referenceDevice p ref := by
  have aux (jobs : List Action) (m : M) (n : S) (h0 : rel m n) :
      rel (jobs.foldl b.run m) (jobs.foldl ref.run n) := by
    induction jobs generalizing m n with
    | nil => exact h0
    | cons a _ ih => exact ih _ _ (h.run m n a h0)
  funext s x t
  unfold launchDevice referenceDevice
  rw [graph_serial]
  exact h.write s _ _ (aux _ _ _ (h.read s x t))

theorem graph_law (p : Shape) {b : Backend M} {ref : Backend S} {rel : M → S → Prop}
    (h : Simulation b ref rel) (i : Inputs) (law : PMF Coins) :
    law.map (execute (launchDevice p b) i) =
      law.map (fun t => some (protocol (referenceDevice p ref) i t)) := by
  rw [graph_refines p h]
  rfl

#print axioms serial_effect
#print axioms graph_serial
#print axioms graph_refines
#print axioms graph_law
end ExpLUT
