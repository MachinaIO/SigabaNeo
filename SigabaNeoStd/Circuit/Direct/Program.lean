import SigabaNeoStd.Circuit.Direct.Library

/-!
# Structural lowering to direct NAND blocks

Public loops and buffer offsets control wiring. Leaves use explicit gate
networks. The only effects at their boundaries are fresh bits and external
ports. Unsupported nodes are errors, even when a component has a machine.
-/
namespace SigabaNeo.Circuit.Direct
open Block

structure Slice where
  buf : String
  start : Nat
  count : Nat
  width : Nat

abbrev Memory := String → Nat → Bus

def Slice.read (s : Slice) (m : Memory) : Bus :=
  fun i => m s.buf (s.start+i/s.width) (i%s.width)

def Slice.size (s : Slice) := s.count * s.width

def Slice.write (s : Slice) (m : Memory) (x : Bus) : Memory :=
  fun b i => if b = s.buf ∧ s.start ≤ i ∧ i < s.start + s.count then
    fun j => if j < s.width then x ((i-s.start)*s.width+j) else false
  else m b i

def readAll (m : Memory) (ins : List Slice) (coins : List Bool) : Bus :=
  ins.foldr (fun s a => append s.size (s.read m) a) fun i => coins.getD i false

def writeAll (m : Memory) (outs : List Slice) (x : Bus) : Memory :=
  (outs.foldl (fun (s,n) o => (o.write s (fun j => x (n+j)), n+o.size)) (m,0)).1

inductive Stage where
  | logic (ins outs : List Slice) (coins : Nat) (body : Kernel)
  | query (name : String) (ins outs : List Slice)

def Stage.work : Stage → Nat
  | .logic _ _ _ k => k.work
  | .query .. => 0

set_option linter.overlappingInstances false in
def Stage.run {M : Type → Type} [Monad M] [Alternative M] (h : Handler M) (m : Memory) :
    Stage → M Memory
  | .logic ins outs n k => do
    let x := readAll m ins []
    guardM (k.valid.all fun b => b.run x 0)
    let cs ← h.coins n
    -- Force the finite output once before storing aliases in the next stage.
    let y := k.data.evaluate (readAll m ins cs)
    let buf := Array.ofFn fun j : Fin (outs.map Slice.size).sum => y.read j
    return writeAll m outs (fun i => buf[i]?.getD false)
  | .query name ins outs => do
    let args := ins.map fun s => ((List.range s.count).map fun i =>
      bits s.width (m s.buf (s.start+i)), s.width)
    let ys ← h.oracle name args (outs.map fun s => (s.count,s.width))
    guardM (ys.length = outs.length)
    (outs.zip ys).foldlM (fun a (o,y) => do
      guardM (y.length = o.count ∧ y.all (· < 2^o.width))
      return o.write a (values o.width y)) m

def select (c w : Nat) : Kernel :=
  let test := if c = 1 then wire 0 else any c
  ⟨seq (pair 1 test (wire c)) (mux w), none⟩

/-- A secret index selects by equality gates. The valid output also
rejects out-of-range indices. -/
def gather (n w d : Nat) : Kernel :=
  let read := fold (if n.log2 < d then n else min n (2^d)) w (constant 0) (fun i =>
    append d (pins 0) (append d (literal i) (pins (d+i*w))))
    (seq (pair 1 (seq (wire w) (Block.eq d)) (pair w (wire (w+2*d)) (wire 0))) (mux w))
  ⟨read, if n ≠ 0 ∧ n.log2 ≥ d then none else some (binary d (lt d) (wire 0) (constant n))⟩

structure Context where
  g : Implementation
  κ : Nat
  env : String → Nat
  lib : Library := library

def Context.slice (c : Context) (r : Ref) (n : Nat) : Except String Slice := do
  let some b := c.g.buffer? r.buf | throw s!"missing buffer {r.buf}"
  let start := r.idx.eval c.κ c.env
  unless start+n ≤ b.length.eval c.κ c.env do throw s!"overrun in {r.buf}"
  return ⟨r.buf,start,n,b.width.eval c.κ c.env⟩

def Context.port (c : Context) (e : String → Nat) (p : Port) (r : Ref) :
    Except String Slice := do
  let s ← c.slice r (p.count.eval 0 e)
  unless s.width = p.width.eval 0 e do throw s!"port width mismatch in {r.buf}"
  return s

def Context.lower (c : Context) : Node → Except String Stage
  | .call op ps ins outs => do
    let d := op.component
    let args := ps.map (·.eval c.κ c.env)
    let some k := c.lib d.name args | throw s!"no NAND circuit for {d.name} {args}"
    unless ins.length = d.inputs.length ∧ outs.length = d.outputs.length do
      throw s!"arity mismatch in {d.name}"
    let read ← (d.inputs.zip ins).mapM fun (p,r) => c.port (d.env args) p r
    let write ← (d.outputs.zip outs).mapM fun (p,r) => c.port (d.env args) p r
    return .logic read write (d.randAt args) k
  | .copy d s n => do
    let a ← c.slice s (n.eval c.κ c.env)
    let b ← c.slice d a.count
    unless a.width = b.width do throw "copy width mismatch"
    return .logic [a] [b] 0 ⟨wire 0,none⟩
  | .select d cond a b => do
    let x ← c.slice cond 1
    let y ← c.slice a 1
    let z ← c.slice b 1
    let o ← c.slice d 1
    unless y.width = o.width ∧ z.width = o.width do throw "select width mismatch"
    return .logic [x,y,z] [o] 0 (select x.width o.width)
  | .gather d b i => do
    let x ← c.slice i 1
    let o ← c.slice d 1
    let some buf := c.g.buffer? b | throw "missing gather buffer"
    let s ← c.slice {buf := b} (buf.length.eval c.κ c.env)
    unless s.width = o.width do throw "gather width mismatch"
    return .logic [x,s] [o] 0 (gather s.count s.width x.width)
  | .oracle name ins outs => do
    return .query name (← ins.mapM fun (r,n) => c.slice r (n.eval c.κ c.env))
      (← outs.mapM fun (r,n) => c.slice r (n.eval c.κ c.env))
  | _ => throw "expected an expanded NAND leaf"

set_option linter.overlappingInstances false
section
variable {M : Type → Type} [Monad M] [Alternative M] (h : Handler M)

mutual
def execute (c : Context) (m : Memory) : Node → M Memory
  | .seq ns => executeAll c m ns
  | .parallel i n b | .loop i n b =>
    (List.range (n.eval c.κ c.env)).foldlM
      (fun s j => execute {c with env := bindVar c.env i j} s b) m
  | .until i n stop b => do
    let (s,_) ← (List.range (n.eval c.κ c.env)).foldlM (fun (s,done) j => do
      if done then return (s,true)
      let d := {c with env := bindVar c.env i j}
      let s ← execute d s b
      let .ok a := d.slice stop 1 | failure
      return (s,(any a.width).run (a.read s) 0)) (m,false)
    return s
  | a => do
    let .ok st := c.lower a | failure
    st.run h m

def executeAll (c : Context) (m : Memory) : List Node → M Memory
  | [] => pure m
  | a :: tail => do executeAll c (← execute c m a) tail
end

def run (g : Implementation) (κ : Nat) (name : String) (args : List (Array Nat))
    (lib : Library := library) : M (List (Array Nat)) := do
  let some a := g.algorithm? name | failure
  let c : Context := ⟨g,κ,g.sizeEnv κ,lib⟩
  guardM (args.length = a.inputs.length)
  let m ← (a.inputs.zip args).foldlM (fun m (b,x) => do
    let some buf := g.buffer? b | failure
    let .ok s := c.slice {buf := b} (buf.length.eval κ c.env) | failure
    guardM (s.count = x.size ∧ x.toList.all (· < 2^s.width))
    return s.write m (values s.width x.toList)) (fun _ _ _ => false)
  let s ← execute h c m (g.body a)
  a.outputs.mapM fun b => do
    let some buf := g.buffer? b | failure
    return Array.ofFn fun i : Fin (buf.length.eval κ c.env) =>
      bits (buf.width.eval κ c.env) (s b i)
end

noncomputable def interact {ops : Nat} (p : Program ops) (x : List Bool) :
    Cslib.ProbOracleComp (Program.Spec ops) (List Bool) := do
  let some a := p.circuit.algorithm? p.alg | pure []
  let ins := Program.wordIn (Program.shapes p.circuit p.κ a.inputs) x
  let r ← (run Program.handler p.circuit p.κ p.alg (ins.map List.toArray)).run
  match r with
  | some ys => pure (Program.wordOf (ys.map Array.toList |>.zip
      ((Program.shapes p.circuit p.κ a.outputs).map (·.2))))
  | none => pure []

def Implements {ops : Nat} (p : Program ops) : Prop := interact p = p.runOracle

theorem joint {ops : Nat} {p : Program ops} (h : Implements p)
    {σ : Type} (o : Fin ops × List Bool → StateT σ PMF (List Bool)) (x : List Bool) (s : σ) :
    Cslib.ProbOracleComp.runWith o (interact p x) s = p.runWith o x s := by
  rw [h]
  rfl

end SigabaNeo.Circuit.Direct
