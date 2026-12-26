import SigabaNeoStd.Machines.Graph.Basic

/-!
# Renaming the buffers and oracles of a graph

To embed a graph `A` in a host graph, its buffers are renamed with a prefix `p`, so that they do
not clash with the buffers of the host (`Graph.Fresh`), and its oracle names are moved by a function
`orc` (for example `chanName f`, which moves the channel `i` to `f i`).

Nothing else is renamed. Named sizes, loop variables and subgraph names keep their names: the host
graph built by `SigabaNeoStd.Machines.Graph.Compose` takes the named sizes and the subgraphs of `A`
as its own, and writes its own code without named sizes or subgraphs. Renaming sizes would not be
sound for costs: the port sizes of an IR may mention variables that are not parameters of the IR,
and those are read from the graph's environment by the cost (`Implementation.callGlue`).

* `Node.prefixed p orc n`, `Subgraph.prefixed`, `Algorithm.prefixed`, `Buffer.prefixed`,
  `Implementation.prefixed`.
* `Node.hasInvoke n`: whether `n` has an `invoke` node; host code without one is unchanged by the
  expansion of subgraphs.
* `Program.prefixed`, `Program.mapChannels`: a program with its graph renamed.
-/

namespace SigabaNeo.Graph

/-- The reference with its buffer name prefixed by `p`. -/
def Ref.prefixed (p : String) (r : Ref) : Ref := { r with buf := p ++ r.buf }

mutual
/-- Prefix every buffer name by `p` and move every oracle name by `orc`. -/
def Node.prefixed (p : String) (orc : String → String) : Node → Node
  | .call op ps ins outs => .call op ps (ins.map (Ref.prefixed p)) (outs.map (Ref.prefixed p))
  | .seq ns => .seq (Node.prefixedAll p orc ns)
  | .parallel i n b => .parallel i n (b.prefixed p orc)
  | .loop i n b => .loop i n (b.prefixed p orc)
  | .until i m s b => .until i m (s.prefixed p) (b.prefixed p orc)
  | .copy d s c => .copy (d.prefixed p) (s.prefixed p) c
  | .select d c a b => .select (d.prefixed p) (c.prefixed p) (a.prefixed p) (b.prefixed p)
  | .gather d buf x => .gather (d.prefixed p) (p ++ buf) (x.prefixed p)
  | .oracle o ins outs => .oracle (orc o) (ins.map fun rc => (rc.1.prefixed p, rc.2))
      (outs.map fun rc => (rc.1.prefixed p, rc.2))
  | .invoke s sz bufs => .invoke s sz (bufs.map (p ++ ·))

/-- `Node.prefixed` on a list. -/
def Node.prefixedAll (p : String) (orc : String → String) : List Node → List Node
  | [] => []
  | n :: ns => n.prefixed p orc :: Node.prefixedAll p orc ns
end

mutual
/-- Whether a node has an `invoke` node. -/
def Node.hasInvoke : Node → Bool
  | .seq ns => Node.hasInvokeAll ns
  | .parallel _ _ b | .loop _ _ b | .until _ _ _ b => b.hasInvoke
  | .invoke .. => true
  | _ => false

/-- `Node.hasInvoke` on a list. -/
def Node.hasInvokeAll : List Node → Bool
  | [] => false
  | n :: ns => n.hasInvoke || Node.hasInvokeAll ns
end

/-- The buffer with its name prefixed by `p`. -/
def Buffer.prefixed (p : String) (b : Buffer) : Buffer := { b with name := p ++ b.name }

/-- The subgraph with its buffer parameters and body renamed. Its name is kept. -/
def Subgraph.prefixed (p : String) (orc : String → String) (g : Subgraph) : Subgraph :=
  { g with bufParams := g.bufParams.map (p ++ ·), body := g.body.prefixed p orc }

/-- The algorithm with its input and output buffers and its body renamed. Its name is kept. -/
def Algorithm.prefixed (p : String) (orc : String → String) (a : Algorithm) : Algorithm :=
  { a with inputs := a.inputs.map (p ++ ·), outputs := a.outputs.map (p ++ ·),
           body := a.body.prefixed p orc }

/-- The graph with every buffer prefixed by `p` and every oracle name moved by `orc`. -/
def Implementation.prefixed (p : String) (orc : String → String) (A : Implementation) :
    Implementation :=
  { A with buffers := A.buffers.map (Buffer.prefixed p),
           subgraphs := A.subgraphs.map (Subgraph.prefixed p orc),
           algorithms := A.algorithms.map (Algorithm.prefixed p orc) }

/-- `R` has the buffers of `A`, renamed with `p`, and no other buffer whose name starts with `p`
followed by a name of `A`'s lookups: `R.buffer? (p ++ b)` is `A.buffer? b` renamed. -/
def HostsBuffers (R A : Implementation) (p : String) : Prop :=
  ∀ b, R.buffer? (p ++ b) = (A.buffer? b).map (Buffer.prefixed p)

end SigabaNeo.Graph

namespace SigabaNeo.Program

open Graph

variable {ops ops' : ℕ}

/-- The program with its graph renamed (`Implementation.prefixed`), with `ops'` channels. -/
def prefixed (P : Program ops) (p : String) (orc : String → String) : Program ops' :=
  { graph := P.graph.prefixed p orc, alg := P.alg, κ := P.κ }

/-- The program with its oracle channel `i` moved to the channel `f i` of a program with `ops'`
channels. -/
def mapChannels (P : Program ops) (f : Fin ops → Fin ops') : Program ops' :=
  P.prefixed "" (chanName f)

end SigabaNeo.Program
