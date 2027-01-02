import SigabaNeoStd.Circuit.Staged.Commands
import SigabaNeoStd.Circuit.Run

/-! Stage component invocations without changing the circuit interpreter's
guards, buffer indices, aliasing, or control flow. The coverage check is on
the entire original program, before expansion. A name alone is insufficient:
each registered meaning must agree on every tuple of arguments and bits. -/
namespace SigabaNeo.Circuit.Staged
open Cslib
open Direct.Compiler (Supported SupportedList SupportedProgram supported_expand)
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {ops : Nat} (lib : Library) (g : Implementation) (κ : Nat)

/-- Wiring and oracle nodes never consume coins. The call case requests
its tape separately, after all input guards have passed. -/
private def wiring : Handler (Original ops) where
  coins _ := failure
  oracle o ins outs := do
    let some i := o.toNat? | failure
    if h : i < ops then
      let a ← OptionT.lift (ProbOracleComp.query (spec := Program.Spec ops)
        (⟨i, h⟩, Program.wordOf ins))
      pure (Program.wordIn outs a)
    else failure

/-- Run one component from its public ports and tape. The machine used for
the cost proof is irrelevant to the call. -/
def call (d : Component) (ps : List Size) (ins outs : List Ref)
    (env : String → Nat) (s : Store) : Exec ops Store := do
  let pv := ps.map (·.eval κ env)
  guardM (ins.length = d.inputs.length ∧ outs.length = d.outputs.length)
  let xs ← external ((d.inputs.zip ins).mapM fun (p, r) =>
    readRef κ s env r (p.count.eval 0 (d.env pv)))
  guardM (d.inputs.zip xs |>.all fun (p, x) => x.all (· < 2 ^ p.width.eval 0 (d.env pv)))
  guardM (d.require pv xs)
  let cs ← draw (d.randAt pv)
  let ys ← issue ⟨d.name,pv,xs,cs⟩
  guardM (ys.length = outs.length)
  external ((outs.zip ys).foldlM (fun s (r,y) => writeRef g κ s env r y) s)

mutual
def node : Node → (String → Nat) → Store → Exec ops Store
  | .call op ps ins outs, env, s => call g κ op.component ps ins outs env s
  | .seq ns, env, s => nodes ns env s
  | .parallel i n b, env, s | .loop i n b, env, s =>
    (List.range (n.eval κ env)).foldlM (fun s k => node b (bindVar env i k) s) s
  | .until i m stop b, env, s => do
    let (s, _) ← (List.range (m.eval κ env)).foldlM (fun (s, done) k =>
      if done then pure (s, true) else do
        let env' := bindVar env i k
        let s ← node b env' s
        let c ← external (readRef κ s env' stop 1)
        return (s, c.headD 0 ≠ 0)) (s, false)
    return s
  | .copy d src c, env, s => external (Node.run g κ wiring (.copy d src c) env s)
  | .select d c a b, env, s => external (Node.run g κ wiring (.select d c a b) env s)
  | .gather d b x, env, s => external (Node.run g κ wiring (.gather d b x) env s)
  | .oracle o ins outs, env, s => external (Node.run g κ wiring (.oracle o ins outs) env s)
  | .invoke .., _, _ => failure

def nodes : List Node → (String → Nat) → Store → Exec ops Store
  | [], _, s => pure s
  | b :: bs, env, s => do nodes bs env (← node b env s)
end

private theorem project_if {α : Type} (b : Bool) (x y : Exec ops α) :
    project lib (if b then x else y) = if b then project lib x else project lib y := by
  cases b <;> rfl

mutual
theorem project_node :
    ∀ b : Node, Supported b (Handles lib) → ∀ env s,
      project lib (ops := ops) (node g κ b env s) = b.run g κ Program.handler env s
  | .call op ps ins outs, h, env, s => by
    rw [Supported,Handles] at h
    simp only [node,call,Node.run,project_bind,project_guard,project_external,project_draw,project_issue,
      Job.result,h,Option.getD_some,pure_bind]
  | .seq ns,h,env,s => by
    rw [node,Node.run]
    exact project_nodes ns (by simpa only [Supported] using h) env s
  | .parallel _ _ b,h,env,s | .loop _ _ b,h,env,s => by
    rw [Supported] at h
    simp only [node,Node.run,project_foldlM,project_node b h]
  | .until _ _ _ b,h,env,s => by
    rw [Supported] at h
    simp only [node,Node.run,project_bind,project_foldlM,project_if,project_pure,
      project_external,project_node b h]
  | .copy ..,_,_,_ | .select ..,_,_,_ | .gather ..,_,_,_ => by
    rw [node,project_external,Node.run,Node.run]
  | .oracle ..,_,_,_ => by
    rw [node,project_external,Node.run,Node.run]
    rfl
  | .invoke ..,_,_,_ => by rw [node,Node.run,project_failure]

theorem project_nodes :
    ∀ bs, SupportedList bs (Handles lib) → ∀ env s,
      project lib (ops := ops) (nodes g κ bs env s) = Node.runAll g κ Program.handler bs env s
  | [],_,env,s => by rw [nodes,Node.runAll,project_pure]
  | b :: bs,h,env,s => by
    rw [SupportedList] at h
    simp only [nodes,Node.runAll,project_bind,project_node b h.1,project_nodes bs h.2]
end

def run (name : String) (args : List (Array Nat)) : Exec ops (List (Array Nat)) := do
  let some a := g.algorithm? name | failure
  guardM (args.length = a.inputs.length)
  guardM (g.inputsFit κ a.inputs args)
  let s ← node g κ (g.body a) (g.sizeEnv κ) (g.initStore κ a.inputs args)
  external (a.outputs.mapM (Store.get s))

theorem project_run (covered : SupportedProgram g (Handles lib)) (name : String)
    (args : List (Array Nat)) :
    project lib (ops := ops) (run g κ name args) = g.run κ Program.handler name args := by
  cases he : g.algorithm? name with
  | none => rw [g.run_of_algorithm?_none κ Program.handler he,run,he]; rfl
  | some a =>
    have mem : a ∈ g.algorithms := List.mem_of_find?_eq_some he
    have ok : Supported (g.body a) (Handles lib) := supported_expand covered.1 (covered.2 a mem)
    rw [g.run_of_algorithm? κ Program.handler he,run,he]
    simp only [project_bind,project_guard,project_node lib g κ _ ok,project_external]

def interact (v : Program ops) (x : List Bool) : Packed ops (List Bool) := do
  let some a := v.circuit.algorithm? v.alg | pure []
  let ins := Program.wordIn (Program.shapes v.circuit v.κ a.inputs) x
  let r ← (run v.circuit v.κ v.alg (ins.map List.toArray)).run
  match r with
  | some ys => pure (Program.wordOf (ys.map Array.toList |>.zip
      ((Program.shapes v.circuit v.κ a.outputs).map (·.2))))
  | none => pure []

theorem erase_interact (v : Program ops) (covered : SupportedProgram v.circuit (Handles lib))
    (x : List Bool) : erase lib (expandDraws (interact v x)) = v.runOracle x := by
  rw [interact,Program.runOracle]
  cases v.circuit.algorithm? v.alg with
  | none => rfl
  | some a =>
    dsimp only
    rw [expand_bind,erase_bind,← project_run lib v.circuit v.κ covered]
    congr 1
    funext r
    cases r <;> rfl

end SigabaNeo.Circuit.Staged
