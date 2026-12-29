import SigabaNeo.Trusted.Circuit.Block
import SigabaNeo.Trusted.Program

/-!
# Open NAND circuits

A phase reads statically addressed wires, gets fresh bits, and exposes wires
to later phases. A query suspends the circuit and installs the reply at its
output ports. The host never calls a component's meaning or precondition.
The gate schedule is indexed by the same phases that execute.
-/
namespace SigabaNeo.Circuit.Direct
open Block Fixed
set_option autoImplicit false
set_option linter.overlappingInstances false

/-- Public wiring addresses can depend on sizes and loop indices only. -/
abbrev WiringEnv := String → Nat

/-- A conditional has two public data ports. Even for a missing port the
test must be computed. Only the chosen missing port causes a rejection. -/
inductive Phase where
  | logic (env sizes : WiringEnv) (ins outs : List Port) (src dst : List Ref)
      (coins : Nat) (kernel : Kernel)
  | copy (env : WiringEnv) (dst src : Ref) (count : Nat)
  | select (env : WiringEnv) (dst cond a b : Ref) (width : Nat) (test choice : Block)
  | query (env : WiringEnv) (channel : String) (ins outs : List (Ref × Size))
  | reject

def Phase.schedule : Phase → Schedule
  | .logic _ _ _ _ _ _ _ k => .plus k.data.schedule
      ((k.valid.map Block.schedule).getD (.cells []))
  | .select _ _ _ _ _ _ t b => .plus t.schedule b.schedule
  | .query .. | .copy .. | .reject => .cells []

def Phase.work (p : Phase) := p.schedule.count

theorem Phase.logic_work (env sizes : WiringEnv) (ins outs : List Port) (src dst : List Ref)
    (n : Nat) (k : Kernel) :
    (logic env sizes ins outs src dst n k).work = k.work := by
  rcases k with ⟨d,_|v⟩ <;> rfl

/-- The only failure here is a public address error. Data are wires.
In particular, no host comparison on a secret word implements a width test. -/
def storeWires {M : Type → Type} [Monad M] [Alternative M] (κ : Nat)
    (s : Store) (env : WiringEnv) (r : Ref) (xs : List Nat) : M Store := do
  let a ← Store.get s r.buf
  let i := r.idx.eval κ env
  guardM (i + xs.length ≤ a.size)
  return s.put r.buf (xs.zipIdx.foldl (fun a (x,j) => a.set! (i+j) x) a)

def selected (t : Bool) (w : Nat) (choice : Block) (a b : Option (List Nat)) :
    Option (List Nat) :=
  let x := append 1 (fun _ => t)
    (append w ((a.getD []).headD 0).testBit ((b.getD []).headD 0).testBit)
  if (if t then a.isSome else b.isSome) then some [bits w (choice.run x)] else none

def Phase.run {M : Type → Type} [Monad M] [Alternative M]
    (g : Implementation) (κ : Nat) (h : Handler M) (s : Store) : Phase → M Store
  | .logic env e ins outs src dst n k => do
    guardM (src.length = ins.length ∧ dst.length = outs.length)
    let xs ← (ins.zip src).mapM fun (p,r) => readRef κ s env r (p.count.eval 0 e)
    guardM (k.valid.all fun b => b.run (inputs e ins xs []) 0)
    let cs ← h.coins n
    let ys := outputs e (k.data.run (inputs e ins xs cs)) 0 outs
    (dst.zip ys).foldlM (fun a (r,y) => storeWires κ a env r y) s
  | .copy env d r n => do
    storeWires κ s env d (← readRef κ s env r n)
  | .select env d c a b w test choice => do
    let v ← readRef κ s env c 1
    let t := test.run (v.headD 0).testBit 0
    let some y := selected t w choice (readRef κ s env a 1) (readRef κ s env b 1) | failure
    storeWires κ s env d y
  | .query env channel ins outs => do
    let xs ← ins.mapM fun (r,n) =>
      return (← readRef κ s env r (n.eval κ env), widthAt g κ env r)
    let ys ← h.oracle channel xs (outs.map fun (r,n) => (n.eval κ env,widthAt g κ env r))
    guardM (ys.length = outs.length)
    (outs.zip ys).foldlM (fun a ((r,n),y) => do
      guardM (y.length = n.eval κ env)
      storeWires κ a env r y) s
  | .reject => failure

/-- The expanded list can be exponentially larger than its public schedule.
An indexed constructor makes it impossible to install an unrelated schedule. -/
inductive Network : Schedule → Type where
  | skip : Network (.cells [])
  | one (p : Phase) : Network p.schedule
  | seq {x y : Schedule} (a : Network x) (b : Network y) : Network (.plus x y)
  | copies {x : Schedule} (n : Nat) (f : Nat → Network x) : Network (.copies n x)

def Network.phases {x : Schedule} : Network x → List Phase
  | .skip => []
  | .one p => [p]
  | .seq a b => a.phases ++ b.phases
  | .copies n f => (List.range n).flatMap fun j => (f j).phases

theorem Network.exact {x : Schedule} (p : Network x) :
    (p.phases.map Phase.work).sum = x.count := by
  induction p with
  | skip => rfl
  | one p => simp [phases, Phase.work]
  | seq _ _ ha hb => simp only [phases,List.map_append,List.sum_append,ha,hb,Schedule.count]
  | @copies x n f ih =>
    simp only [phases,Schedule.count]
    suffices ∀ l : List Nat, ((l.flatMap fun i => (f i).phases).map Phase.work).sum =
        l.length * x.count by simpa using this (List.range n)
    intro l
    induction l with
    | nil => simp
    | cons i is h =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,h,List.length_cons,
        Nat.succ_mul,Nat.add_comm x.count]

/-- Delay the wiring of all iterations until execution. The schedule is
the index of the physical circuit and cannot be declared independently. -/
structure Plan where
  schedule : Schedule
  build : Unit → Network schedule

namespace Plan
def phases (p : Plan) := (p.build ()).phases
def work (p : Plan) := p.schedule.count

theorem work_exact (p : Plan) : p.work = (p.phases.map Phase.work).sum :=
  (p.build ()).exact.symm

def skip : Plan := ⟨.cells [],fun _ => .skip⟩
def one (p : Phase) : Plan := ⟨p.schedule,fun _ => .one p⟩
def seq (a b : Plan) : Plan :=
  ⟨.plus a.schedule b.schedule, fun _ => .seq (a.build ()) (b.build ())⟩

def copies (n : Nat) (f : Nat → Plan) (h : ∀ i, (f i).schedule = (f 0).schedule) : Plan :=
  ⟨.copies n (f 0).schedule, fun _ => .copies n fun i => (h i) ▸ (f i).build ()⟩

def series (l : List Nat) (f : Nat → Plan) : Plan :=
  l.foldr (fun j s => seq (f j) s) skip

theorem copies_phases (n : Nat) (f : Nat → Plan) (h : ∀ i, (f i).schedule = (f 0).schedule) :
    (copies n f h).phases = (List.range n).flatMap fun i => (f i).phases := by
  have move {x y : Schedule} (e : x = y) (p : Network x) :
      (e ▸ p : Network y).phases = p.phases := by cases e; rfl
  simp only [phases,copies,Network.phases,move]

theorem series_phases (l : List Nat) (f : Nat → Plan) :
    (series l f).phases = l.flatMap fun i => (f i).phases := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg ((f i).phases ++ ·) ih

/-- The public interface uses the same buffer header as the specification.
A network cannot obtain values by calling any algorithm in that specification. -/
def run {M : Type → Type} [Monad M] [Alternative M]
    (p : Plan) (g : Implementation) (κ : Nat) (h : Handler M)
    (name : String) (args : List (Array Nat)) : M (List (Array Nat)) := do
  let some a := g.algorithm? name | failure
  guardM (args.length = a.inputs.length)
  let env := g.sizeEnv κ
  guardM ((a.inputs.zip args).all fun (b,x) => match g.buffer? b with
    | some buf => x.size == buf.length.eval κ env && x.toList.all (· < 2 ^ buf.width.eval κ env)
    | none => false)
  let s₀ : Store := g.buffers.map fun b => (b.name, Array.replicate (b.length.eval κ env) 0)
  let s₀ := (a.inputs.zip args).foldl (fun s (b,x) => s.put b x) s₀
  let s ← p.phases.foldlM (Phase.run g κ h) s₀
  a.outputs.mapM (Store.get s)

variable {ops : Nat}

noncomputable def interact (p : Plan) (v : Program ops) (x : List Bool) :
    Cslib.ProbOracleComp (Program.Spec ops) (List Bool) := do
  let some a := v.circuit.algorithm? v.alg | pure []
  let ins := Program.wordIn (Program.shapes v.circuit v.κ a.inputs) x
  let r ← (p.run v.circuit v.κ Program.handler v.alg (ins.map List.toArray)).run
  match r with
  | some ys => pure (Program.wordOf (ys.map Array.toList |>.zip
      ((Program.shapes v.circuit v.κ a.outputs).map (·.2))))
  | none => pure []

def Implements (p : Plan) (v : Program ops) : Prop := p.interact v = v.runOracle
end Plan

/-- The family receives no data, random values, or oracle replies. -/
abbrev Family := Implementation → Nat → String → Plan

def Family.empty : Family := fun _ _ _ => Plan.skip

end SigabaNeo.Circuit.Direct
