import SigabaNeoStd.Machines.Graph.Rename

/-!
# Replacing the oracle nodes of an embedded graph

A reduction runs an adversary's graph `A` inside its own graph. The adversary's buffers are renamed
with the prefix `ap`, and every `oracle` node is replaced by a node `R o ins outs` that answers the
query itself. This is the transformation of the Regev reduction
(`SigabaNeoStd.Examples.Regev.ReductionGraph`), stated once for any replacement `R`:

* `Node.xf A R ctx ctxL n`: rename as `Node.prefixed ap`, replace every oracle node by `R`, and pass
  width arguments to every `invoke`;
* `subgraph A R g`, `top A R n`: the transformation inside a subgraph and at the top level.

**Widths inside subgraphs.** A replacement reads and writes the adversary's regions with IRs whose
port widths are those of the buffers. Inside a subgraph a buffer parameter has no width of its own,
so every transformed subgraph takes the widths as extra size parameters: `wb A x` for its buffer
parameter `x` and `wl A x` for the buffer literally named `x`, for every name `x` of `GN A`. An
`invoke` passes them; at the top level they are the widths of the declared buffers (`wexp`). These
parameter names start with a prefix longer than every name of `A` (`pre A`), so they never meet a
name of `A`.

The region triples passed to `R` are (reference, number of elements, width of the buffer).
-/

namespace SigabaNeo.Graph.OracleXf

open SigabaNeo.Graph

/-! ### Names of a graph -/

mutual
/-- Every name occurring in a node: buffers, oracle and subgraph names, loop variables and the
variables of every size. -/
def Node.names : Node → List String
  | .call _ ps ins outs => ps.flatMap Size.vars ++ (ins ++ outs).flatMap refNames
  | .seq ns => Node.namesAll ns
  | .parallel i n b | .loop i n b => i :: n.vars ++ Node.names b
  | .until i m s b => i :: m.vars ++ refNames s ++ Node.names b
  | .copy d s c => refNames d ++ refNames s ++ c.vars
  | .select d c a b => [d, c, a, b].flatMap refNames
  | .gather d buf x => buf :: refNames d ++ refNames x
  | .oracle o ins outs => o :: (ins ++ outs).flatMap fun (r, c) => refNames r ++ c.vars
  | .invoke s sz bufs => s :: sz.flatMap Size.vars ++ bufs

/-- `Node.names` of a list. -/
def Node.namesAll : List Node → List String
  | [] => []
  | n :: ns => Node.names n ++ Node.namesAll ns

/-- The names of a reference. -/
def refNames (r : Ref) : List String :=
  r.buf :: r.idx.base.vars ++ r.idx.terms.flatMap fun (v, c) => v :: c.vars
end

/-- Every name occurring in a graph. -/
def names (A : Implementation) : List String :=
  A.sizes.flatMap (fun (x, e) => x :: e.vars) ++
  A.buffers.flatMap (fun b => b.name :: b.length.vars ++ b.width.vars) ++
  A.subgraphs.flatMap (fun g => g.name :: g.sizeParams ++ g.bufParams ++ Node.names g.body) ++
  A.algorithms.flatMap (fun a => a.name :: a.inputs ++ a.outputs ++ Node.names a.body)

/-- A prefix longer than every name of `A`. -/
def pre (A : Implementation) : String :=
  String.ofList (List.replicate ((names A).foldl (fun k x => max k x.length) 0 + 1) '#')

/-- The width parameter of the buffer parameter `x`. -/
def wb (A : Implementation) (x : String) : String := pre A ++ "b" ++ x

/-- The width parameter of the buffer literally named `x`. -/
def wl (A : Implementation) (x : String) : String := pre A ++ "l" ++ x

/-- A loop variable that is no name of `A`. -/
def jv (A : Implementation) : String := pre A ++ "j"

/-- The buffer names a subgraph may reach: the buffers named in every subgraph and the buffer
parameters. -/
def GN (A : Implementation) : List String :=
  A.subgraphs.flatMap fun g => g.bufParams ++ Node.names g.body

/-- The width of the declared buffer `x` (`0` if there is none), as `widthAt` reads it. -/
def wexp (A : Implementation) (x : String) : Size := ((A.buffer? x).map (·.width)).getD 0

/-- The declared length of a buffer of `A`. -/
def lexp (A : Implementation) (x : String) : Size := ((A.buffer? x).map (·.length)).getD 0

/-- The prefix of the adversary's buffers in the host graph. -/
def ap : String := "a"

/-! ### The transformation -/

section Xf

variable (A : Implementation)
  (R : String → List (Ref × Size × Size) → List (Ref × Size × Size) → Node)

/-- The width arguments of an `invoke s _ bufs` for the buffer parameters of `s`: the width of the
argument buffer, or of the buffer literally named as the parameter when no argument is given. -/
def wbArgs (ctx ctxL : String → Size) (s : String) (bufs : List String) : List Size :=
  match A.subgraphs.find? (·.name == s) with
  | some g => g.bufParams.zipIdx.map fun (x, i) => (bufs[i]?.map ctx).getD (ctxL x)
  | none => []

mutual
/-- The transformation of a node, with `ctx x` the width of the buffer named `x` in scope and
`ctxL x` the width of the buffer literally named `x`. -/
def Node.xf (ctx ctxL : String → Size) : Node → Node
  | .call op ps ins outs => .call op ps (ins.map (Ref.prefixed ap)) (outs.map (Ref.prefixed ap))
  | .seq ns => .seq (Node.xfAll ctx ctxL ns)
  | .parallel i n b => .parallel i n (Node.xf ctx ctxL b)
  | .loop i n b => .loop i n (Node.xf ctx ctxL b)
  | .until i m s b => .until i m (s.prefixed ap) (Node.xf ctx ctxL b)
  | .copy d s c => .copy (d.prefixed ap) (s.prefixed ap) c
  | .select d c a b => .select (d.prefixed ap) (c.prefixed ap) (a.prefixed ap) (b.prefixed ap)
  | .gather d buf x => .gather (d.prefixed ap) (ap ++ buf) (x.prefixed ap)
  | .oracle o ins outs => R o (ins.map fun (r, c) => (r.prefixed ap, c, ctx r.buf))
      (outs.map fun (r, c) => (r.prefixed ap, c, ctx r.buf))
  | .invoke s sz bufs => .invoke s (wbArgs A ctx ctxL s bufs ++ (GN A).map ctxL ++ sz)
      (bufs.map (ap ++ ·))

/-- `Node.xf` on a list. -/
def Node.xfAll (ctx ctxL : String → Size) : List Node → List Node
  | [] => []
  | n :: ns => Node.xf ctx ctxL n :: Node.xfAll ctx ctxL ns
end

/-- The transformed subgraph: width parameters first, then the size parameters of `g`. -/
def subgraph (g : Subgraph) : Subgraph where
  name := g.name
  sizeParams := g.bufParams.map (wb A) ++ (GN A).map (wl A) ++ g.sizeParams
  bufParams := g.bufParams.map (ap ++ ·)
  body := Node.xf A R (fun x => .var (if x ∈ g.bufParams then wb A x else wl A x))
    (fun x => .var (wl A x)) g.body

/-- The transformation at the top level, where every name is a declared buffer. -/
def top (n : Node) : Node := Node.xf A R (wexp A) (wexp A) n

end Xf

/-! ### Small helpers for host code -/

/-- A buffer of constant shape. -/
def cbuf (name : String) (len wid : ℕ) : Buffer := ⟨name, .const len, .const wid⟩

/-- A reference to element `0` of a buffer. -/
def fr (b : String) : Ref := { buf := b }

/-- A reference at a constant offset. -/
def frc (b : String) (k : ℕ) : Ref := { buf := b, idx := { base := .const k } }

/-- A reference at `c` times the loop variable `j`. -/
def frj (b : String) (j : String) (c : ℕ) : Ref := { buf := b, idx := { terms := [(j, .const c)] } }

/-- A reference at the constant offset `k` plus `c` times the loop variable `j`. -/
def frcj (b : String) (k : ℕ) (j : String) (c : ℕ) : Ref :=
  { buf := b, idx := { base := .const k, terms := [(j, .const c)] } }

/-- A constant size. -/
abbrev cs (k : ℕ) : Size := .const k

end SigabaNeo.Graph.OracleXf
