import SigabaNeo.Trusted.Circuit.Component

/-!
# Implementation circuits

A submission gives each algorithm as a circuit in this fixed syntax (`docs/CIRCUIT.md`). The circuit is
written with `κ` free; its run (below), the costs (`SigabaNeo.Trusted.Circuit.Cost`,
`SigabaNeo.Program.cost`), the LaTeX document and the web page are all derived from it.

| node | meaning |
| --- | --- |
| `call` | call one implementation of a Component once, with its size parameters as expressions |
| `seq` | run in order |
| `parallel i n` | run the body for each `i < n` independently; the iterations write disjoint places |
| `loop i n` | run the body for `i = 0, …, n - 1` in order |
| `until i m stop` | run the body at most `m` times, stopping after the first round whose `stop` element is nonzero |
| `copy`, `select`, `gather` | move data, choose by a condition, read at a data-dependent index |
| `oracle` | call an oracle of the problem |
| `invoke` | call a named subcircuit; it is expanded in place for runs and costs |

There is no reduction node: a parallel sum is a `loop` of `parallel` rounds. An NTT is a `loop` of
`log N` rounds of `N / 2` parallel butterflies.

**Buffers and indices.** Every buffer has a length (in elements) and an element width (in bits),
both size expressions in `κ` and the named sizes. A reference reads or writes consecutive elements
of a buffer from an `Index`: a base plus loop variables times coefficients, all size expressions,
so an NTT round can index `j + 2^s k`.

**Meaning.** `Implementation.run` runs an algorithm at a given `κ` on its input buffers and a
sequence of fair coins, and returns its output buffers; every call of a randomized Component takes the
next `rand` coins. `Implementation.law` is the law of the outputs over uniform coins. Every buffer
that is not an input starts at zero. `parallel` iterations run in order; `Check` proves for each
`parallel` node that its iterations write disjoint places.

**Components are not listed.** A `call` node carries the Component and the implementation it chooses (`Op`).
Neither the problem nor the submission declares which Components it uses: `Implementation.ops` collects
them from the circuit.
-/

namespace SigabaNeo.Circuit

/-- A position in a buffer: `base + Σ coef · var`. -/
structure Index where
  base : Size := 0
  terms : List (String × Size) := []
  deriving Repr, Inhabited, BEq

/-- Consecutive elements of a buffer, from an index. -/
structure Ref where
  buf : String
  idx : Index := {}
  deriving Repr, Inhabited, BEq

/-- A buffer: `length` elements of `width` bits. -/
structure Buffer where
  name : String
  length : Size
  width : Size
  deriving Repr, Inhabited, BEq

/-- A Component together with the implementation a call chooses. -/
structure Op where
  component : Component
  impl : Impl component

/-- The nodes of an implementation circuit. -/
inductive Node where
  | call (op : Op) (params : List Size) (ins outs : List Ref)
  | seq (ns : List Node)
  | parallel (i : String) (n : Size) (body : Node)
  | loop (i : String) (n : Size) (body : Node)
  | until (i : String) (m : Size) (stop : Ref) (body : Node)
  /-- `count` elements from `src` to `dst`. -/
  | copy (dst src : Ref) (count : Size)
  /-- `dst := a` if the element `c` is nonzero, else `b`. -/
  | select (dst c a b : Ref)
  /-- `dst := buf[x]`, where `x` is the element at `idx`. -/
  | gather (dst : Ref) (buf : String) (idx : Ref)
  /-- Query the oracle `name` with the elements at the inputs, and write its answer. Each port is a
  reference and a number of elements. As for a call, every element read must fit the width of its
  buffer. -/
  | oracle (name : String) (ins outs : List (Ref × Size))
  /-- A call of a named subcircuit, with its size and buffer arguments. -/
  | invoke (sub : String) (sizes : List Size) (bufs : List String)

instance : Inhabited Node := ⟨.seq []⟩

/-- A named subcircuit: a function for readability and reuse. -/
structure Subcircuit where
  name : String
  sizeParams : List String := []
  bufParams : List String := []
  body : Node
  deriving Inhabited

/-- An algorithm of the primitive (key generation, encryption, …) as a circuit. -/
structure Algorithm where
  name : String
  inputs : List String
  outputs : List String
  body : Node
  deriving Inhabited

/-- The implementation part of a submission. Costs are not declared: they are computed. -/
structure Implementation where
  name : String
  /-- The version of the circuit language declared by the problem. -/
  vocabulary : ℕ := 1
  /-- Named sizes, each a size expression in `κ` and the earlier names. -/
  sizes : List (String × Size) := []
  buffers : List Buffer
  subcircuits : List Subcircuit := []
  algorithms : List Algorithm
  /-- The Lean names of the computational assumptions of the security theorem. -/
  assumptions : List String := []
  deriving Inhabited

/-! ### Renaming and substitution -/

def Index.mapSizes (f : Size → Size) (x : Index) : Index :=
  { base := f x.base, terms := x.terms.map fun (v, c) => (v, f c) }

/-- Substitute in an index; a substituted variable moves its term into the base. -/
def Index.subst (σ : String → Option Size) (x : Index) : Index :=
  let (moved, kept) := x.terms.partition fun (v, _) => (σ v).isSome
  { base := moved.foldl (fun b (v, c) => .add b (.mul (c.subst σ) ((σ v).getD 0))) (x.base.subst σ)
    terms := kept.map fun (v, c) => (v, c.subst σ) }

def Ref.subst (σ : String → Option Size) (r : Ref) : Ref := { r with idx := r.idx.subst σ }

def Ref.rename (ρ : String → String) (r : Ref) : Ref := { r with buf := ρ r.buf }

mutual
/-- Substitute size variables and rename buffers. Loop variables are not substituted below their
binder. -/
def Node.map (σ : String → Option Size) (ρ : String → String) : Node → Node
  | .call op ps ins outs => .call op (ps.map (·.subst σ))
      (ins.map fun r : Ref => (r.subst σ).rename ρ) (outs.map fun r : Ref => (r.subst σ).rename ρ)
  | .seq ns => .seq (Node.mapAll σ ρ ns)
  | .parallel i n b => .parallel i (n.subst σ) (b.map (fun x => if x = i then none else σ x) ρ)
  | .loop i n b => .loop i (n.subst σ) (b.map (fun x => if x = i then none else σ x) ρ)
  | .until i m s b =>
    .until i (m.subst σ) ((s.subst σ).rename ρ) (b.map (fun x => if x = i then none else σ x) ρ)
  | .copy d s c => .copy ((d.subst σ).rename ρ) ((s.subst σ).rename ρ) (c.subst σ)
  | .select d c a b => .select ((d.subst σ).rename ρ) ((c.subst σ).rename ρ)
      ((a.subst σ).rename ρ) ((b.subst σ).rename ρ)
  | .gather d buf x => .gather ((d.subst σ).rename ρ) (ρ buf) ((x.subst σ).rename ρ)
  | .oracle o ins outs => .oracle o (ins.map fun (r, c) => ((r.subst σ).rename ρ, c.subst σ))
      (outs.map fun (r, c) => ((r.subst σ).rename ρ, c.subst σ))
  | .invoke s sz bufs => .invoke s (sz.map (·.subst σ)) (bufs.map ρ)

def Node.mapAll (σ : String → Option Size) (ρ : String → String) : List Node → List Node
  | [] => []
  | n :: ns => n.map σ ρ :: Node.mapAll σ ρ ns
end

/-- A substitution from a list of pairs. -/
def substOf (ps : List (String × Size)) : String → Option Size := fun x => ps.lookup x

/-- A renaming from a list of pairs. -/
def renameOf (ps : List (String × String)) : String → String := fun x => (ps.lookup x).getD x

/-- The body of a subcircuit at its arguments. -/
def Subcircuit.instantiate (g : Subcircuit) (sizes : List Size) (bufs : List String) : Node :=
  g.body.map (substOf (g.sizeParams.zip sizes)) (renameOf (g.bufParams.zip bufs))

mutual
/-- Replace each `invoke` by the body of its subcircuit, once. -/
def Node.inline (subs : List Subcircuit) : Node → Node
  | .seq ns => .seq (Node.inlineAll subs ns)
  | .parallel i n b => .parallel i n (b.inline subs)
  | .loop i n b => .loop i n (b.inline subs)
  | .until i m s b => .until i m s (b.inline subs)
  | .invoke s sz bufs => match subs.find? (·.name == s) with
    | some g => g.instantiate sz bufs
    | none => .invoke s sz bufs
  | n => n

def Node.inlineAll (subs : List Subcircuit) : List Node → List Node
  | [] => []
  | n :: ns => n.inline subs :: Node.inlineAll subs ns
end

/-- Expand subcircuits. A subcircuit only invokes earlier ones, so `subs.length` rounds suffice. -/
def Node.expand (subs : List Subcircuit) (n : Node) : Node :=
  (List.range (subs.length + 1)).foldl (fun n _ => n.inline subs) n

mutual
/-- The implementations called in a node, in order of call. -/
def Node.ops : Node → List Op
  | .call op .. => [op]
  | .seq ns => Node.opsAll ns
  | .parallel _ _ b | .loop _ _ b | .until _ _ _ b => b.ops
  | _ => []

def Node.opsAll : List Node → List Op
  | [] => []
  | n :: ns => n.ops ++ Node.opsAll ns
end

/-- Whether two `Op`s have the same Component name and implementation label. -/
def Op.same (o o' : Op) : Bool := o.component.name == o'.component.name && o.impl.label == o'.impl.label

/-- Keep the first `Op` of each Component name and implementation label. -/
def Op.dedup (os : List Op) : List Op :=
  os.foldl (fun acc o => if acc.any (Op.same o) then acc else acc ++ [o]) []

namespace Implementation

variable (impl : Implementation)

/-- The implementations of Components the circuit calls, one per Component name and label, collected from its
algorithms and subcircuits. -/
def ops : List Op :=
  Op.dedup (impl.algorithms.flatMap (·.body.ops) ++ impl.subcircuits.flatMap (·.body.ops))

def buffer? (b : String) : Option Buffer := impl.buffers.find? (·.name == b)
def algorithm? (name : String) : Option Algorithm := impl.algorithms.find? (·.name == name)

/-- Replace the named sizes by their definitions, leaving `κ` and loop variables. -/
def resolve (e : Size) : Size :=
  impl.sizes.reverse.foldl (fun e (x, d) => e.subst1 x d) e

/-- The values of the named sizes at `κ`. -/
def sizeEnv (κ : ℕ) : String → ℕ :=
  impl.sizes.foldl (fun env (x, d) => fun y => if y = x then d.eval κ env else env y) fun _ => 0

/-- The body of an algorithm with its subcircuits expanded. -/
def body (a : Algorithm) : Node := a.body.expand impl.subcircuits

end Implementation

/-! ### Meaning

A circuit runs in any monad `m` that can fail, given a `Handler`: where the coins come from and how
the oracles answer. The same definition gives the computable run on a list of coins (`Run`,
`Implementation.runWith`), used for test vectors, and the law of a circuit program
(`SigabaNeo.Trusted.Program`). -/

/-- Fail unless `b`. -/
def guardM {m : Type → Type} [Monad m] [Alternative m] (b : Bool) : m Unit :=
  if b then pure () else failure

/-- What a run needs from its environment. `coins n` gives `n` fair coins; `oracle o ins outs`
answers a query of the oracle `o` on the input ports `ins` (elements and their width) with the
output ports, `outs` giving the number of elements and the width of each. -/
structure Handler (m : Type → Type) where
  coins : ℕ → m (List Bool)
  oracle : String → List (List ℕ × ℕ) → List (ℕ × ℕ) → m (List (List ℕ))

/-- A computation that reads fair coins from a sequence and may fail. -/
abbrev Run := StateT (List Bool) Option

/-- The next `n` coins. -/
def Run.coins (n : ℕ) : Run (List Bool) := fun cs =>
  if n ≤ cs.length then some (cs.take n, cs.drop n) else none

/-- The contents of the buffers. -/
abbrev Store := List (String × Array ℕ)

def Store.put (s : Store) (b : String) (a : Array ℕ) : Store :=
  s.map fun (x, v) => if x = b then (x, a) else (x, v)

def Index.eval (κ : ℕ) (env : String → ℕ) (x : Index) : ℕ :=
  x.base.eval κ env + (x.terms.map fun (v, c) => c.eval κ env * env v).sum

section Run

variable {m : Type → Type} [Monad m] [Alternative m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m)

def Store.get (s : Store) (b : String) : m (Array ℕ) :=
  match s.lookup b with
  | some a => pure a
  | none => failure

/-- Read `count` elements at a reference. -/
def readRef (s : Store) (env : String → ℕ) (r : Ref) (count : ℕ) : m (List ℕ) := do
  let a ← Store.get s r.buf
  let i := r.idx.eval κ env
  guardM (i + count ≤ a.size)
  return (List.range count).map fun k => a[i + k]!

/-- Write elements at a reference, checking the bounds and the element width. -/
def writeRef (s : Store) (env : String → ℕ) (r : Ref) (xs : List ℕ) : m Store := do
  let a ← Store.get s r.buf
  let some b := impl.buffer? r.buf | failure
  let i := r.idx.eval κ env
  guardM (i + xs.length ≤ a.size)
  guardM (xs.all fun x => x < 2 ^ b.width.eval κ env)
  return s.put r.buf (xs.zipIdx.foldl (fun a (x, k) => a.set! (i + k) x) a)

/-- Bind a loop variable. -/
def bindVar (env : String → ℕ) (i : String) (k : ℕ) : String → ℕ :=
  fun x => if x = i then k else env x

/-- The element width of the buffer of a reference. -/
def widthAt (env : String → ℕ) (r : Ref) : ℕ :=
  ((impl.buffer? r.buf).map fun b => b.width.eval κ env).getD 0

mutual
/-- Run a node on an expanded circuit. -/
def Node.run : Node → (String → ℕ) → Store → m Store
  | .call op ps ins outs, env, s => do
    let d := op.component
    let pv := ps.map (·.eval κ env)
    guardM (ins.length = d.inputs.length ∧ outs.length = d.outputs.length)
    let xs ← (d.inputs.zip ins).mapM fun (p, r) => readRef κ s env r (p.count.eval 0 (d.env pv))
    guardM (d.inputs.zip xs |>.all fun (p, x) => x.all (· < 2 ^ p.width.eval 0 (d.env pv)))
    guardM (d.require pv xs)
    let ys := d.meaning pv xs (← H.coins (d.randAt pv))
    guardM (ys.length = outs.length)
    (outs.zip ys).foldlM (fun s (r, y) => writeRef impl κ s env r y) s
  | .seq ns, env, s => Node.runAll ns env s
  | .parallel i n b, env, s | .loop i n b, env, s =>
    (List.range (n.eval κ env)).foldlM (fun s k => b.run (bindVar env i k) s) s
  | .until i m stop b, env, s => do
    let (s, _) ← (List.range (m.eval κ env)).foldlM (fun (s, done) k =>
      if done then pure (s, true) else do
        let env' := bindVar env i k
        let s ← b.run env' s
        let c ← readRef κ s env' stop 1
        return (s, c.headD 0 ≠ 0)) (s, false)
    return s
  | .copy d src c, env, s => do
    writeRef impl κ s env d (← readRef κ s env src (c.eval κ env))
  | .select d c a b, env, s => do
    let x ← readRef κ s env c 1
    let r := if x.headD 0 ≠ 0 then a else b
    writeRef impl κ s env d (← readRef κ s env r 1)
  | .gather d buf x, env, s => do
    let k ← readRef κ s env x 1
    let a ← Store.get s buf
    let some v := a[k.headD 0]? | failure
    writeRef impl κ s env d [v]
  | .oracle o ins outs, env, s => do
    let xs ← ins.mapM fun (r, c) => do
      return (← readRef κ s env r (c.eval κ env), widthAt impl κ env r)
    guardM (xs.all fun (x, w) => x.all (· < 2 ^ w))
    let ys ← H.oracle o xs (outs.map fun (r, c) => (c.eval κ env, widthAt impl κ env r))
    guardM (ys.length = outs.length)
    (outs.zip ys).foldlM (fun s ((r, c), y) => do
      guardM (y.length = c.eval κ env)
      writeRef impl κ s env r y) s
  | .invoke .., _, _ => failure

def Node.runAll : List Node → (String → ℕ) → Store → m Store
  | [], _, s => pure s
  | n :: ns, env, s => do Node.runAll ns env (← n.run env s)
end

/-- Run an algorithm at `κ` on its input buffers. Every buffer that is not an input starts at
zero. An input must have the length of its buffer and fit its width, as a write must. -/
def Implementation.run (alg : String) (inputs : List (Array ℕ)) : m (List (Array ℕ)) := do
  let some a := impl.algorithm? alg | failure
  guardM (inputs.length = a.inputs.length)
  let env := impl.sizeEnv κ
  guardM ((a.inputs.zip inputs).all fun (b, x) => match impl.buffer? b with
    | some buf => x.size == buf.length.eval κ env && x.toList.all (· < 2 ^ buf.width.eval κ env)
    | none => false)
  let s₀ : Store := impl.buffers.map fun b => (b.name, Array.replicate (b.length.eval κ env) 0)
  let s₀ := (a.inputs.zip inputs).foldl (fun s (b, x) => s.put b x) s₀
  let s ← (impl.body a).run impl κ H env s₀
  a.outputs.mapM (Store.get s)

end Run

/-- Run an algorithm on a list of coins, with an oracle answering in `Run`, ignoring the coins it
leaves. -/
def Implementation.runWith (impl : Implementation) (κ : ℕ)
    (O : String → List (List ℕ × ℕ) → List (ℕ × ℕ) → Run (List (List ℕ))) (alg : String)
    (inputs : List (Array ℕ)) (coins : List Bool) : Option (List (Array ℕ)) :=
  (impl.run κ ⟨Run.coins, O⟩ alg inputs coins).map (·.1)

end SigabaNeo.Circuit
