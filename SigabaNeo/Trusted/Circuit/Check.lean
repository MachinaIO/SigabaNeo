import SigabaNeo.Trusted.Circuit.Cost

/-!
# Static checks

`Implementation.errors` lists every violation of the generic rules (`docs/CIRCUIT.md`); a valid
implementation has none, which `decide` can confirm (`Implementation.Valid`). There are no
per-problem prohibition lists. The rules:

* Names are unique, every reference names a declared buffer, Component, subcircuit or variable in scope,
  and calls pass as many sizes and references as declared. A subcircuit only invokes earlier ones.
* A named size mentions only `κ` and earlier names; a Component's sizes mention only its parameters.
* The sizes of a Component (ports, random bits) and the cost of an implementation do not mention `κ`.
* One Component name and implementation label name one implementation.
* Oracles are called only from `oracle` nodes: a Component machine has no oracle channel by
  construction (`ComponentMachine`).
* **No parallel iteration reads or writes a location written by another iteration.**
  A read may share the write’s block in its own iteration. For every pair of writes to the
  same buffer in the body (outputs of calls, destinations of `copy`, `select`, `gather` and
  oracle answers), with `c` the coefficient of the parallel variable, either the writes are
  blocked (`b' ≥ b + c n`) or interleaved (equal `c`, `b + w ≤ b'` and `b' + w' ≤ b + c`), where
  `b` is the rest of the index and `w` the span of one iteration, and each write has `c ≥ w`.
  The inequalities are decided on polynomial normal forms in which `κ`, variables, `⌈log₂ ·⌉`
  and `2^·` terms are atoms; every atom is nonnegative, so nonnegative coefficients prove them.

The rules on Component randomness and on steps that do not depend on input values are part of `Impl`.
-/

namespace SigabaNeo.Circuit

/-! ### Polynomial normal forms -/

/-- A monomial: a sorted list of atoms, each written as a key. -/
abbrev Mono := List String

/-- A polynomial with integer coefficients over atoms. -/
abbrev Poly := List (Mono × ℤ)

namespace Poly

def norm (p : Poly) : Poly :=
  let keys := (p.map (·.1)).eraseDups
  (keys.map fun k => (k, ((p.filter (·.1 == k)).map (·.2)).sum)).filter (·.2 != 0)

def add (p q : Poly) : Poly := norm (p ++ q)
def neg (p : Poly) : Poly := p.map fun (m, c) => (m, -c)
def sub (p q : Poly) : Poly := add p (neg q)

/-- Insert into a sorted list. -/
def insertSorted (x : String) : List String → List String
  | [] => [x]
  | y :: ys => if decide (x ≤ y) then x :: y :: ys else y :: insertSorted x ys

def mulMono (a b : Mono) : Mono := b.foldl (fun m x => insertSorted x m) a

def mul (p q : Poly) : Poly := norm (p.flatMap fun (m, c) => q.map fun (n, d) => (mulMono m n, c * d))

/-- All coefficients nonnegative: the polynomial is nonnegative when every atom is. -/
def nonneg (p : Poly) : Bool := (norm p).all (0 ≤ ·.2)

end Poly

/-- A key naming an atom. -/
def _root_.SigabaNeo.Size.key : {idx : Size.Kind} → [Fact (idx = .exact)] → Size idx → String
  | _, _, .const n => toString n
  | _, _, .kappa => "κ"
  | _, _, .var x => "v:" ++ x
  | _, _, .add a b => "(" ++ a.key ++ "+" ++ b.key ++ ")"
  | _, _, .mul a b => "(" ++ a.key ++ "*" ++ b.key ++ ")"
  | _, _, .clog2 a => "clog(" ++ a.key ++ ")"
  | _, _, .pow2 a => "pow(" ++ a.key ++ ")"
  | _, _, .nthRoot q a => "nthRoot(" ++ toString q ++ "," ++ a.key ++ ")"
  | _, h, .exponential .. => nomatch h.out

/-- The normal form. -/
def _root_.SigabaNeo.Size.poly : {idx : Size.Kind} → [Fact (idx = .exact)] → Size idx → Poly
  | _, _, .const n => Poly.norm [([], (n : ℤ))]
  | _, _, .add a b => Poly.add a.poly b.poly
  | _, _, .mul a b => Poly.mul a.poly b.poly
  | .exact, _, e => [([e.key], 1)]
  | _, h, .exponential .. => nomatch h.out

/-- `a ≥ b` for every value of the atoms. -/
def _root_.SigabaNeo.Size.geq (a b : Size) : Bool := (Poly.sub a.poly b.poly).nonneg

/-- `a = b` as polynomials. -/
def _root_.SigabaNeo.Size.eqv (a b : Size) : Bool := (Poly.sub a.poly b.poly).norm.isEmpty

/-! ### Parallel memory accesses -/

/-- A range and the loops between it and the parallel node being checked. -/
structure Access where
  ref : Ref
  count : Size
  loops : List (String × Size)
  write : Bool
  deriving Repr, Inhabited

section Accesses

variable (impl : Implementation)

mutual
/-- Reads and writes of an expanded node. A data-dependent gather may read any element. -/
def Node.accesses (loops : List (String × Size)) : Node → List Access
  | .call op ps ins outs =>
    let σ := substOf (op.component.params.zip ps)
    ((op.component.inputs.zip ins).map fun (p, r) => ⟨r, p.count.subst σ, loops, false⟩) ++
    ((op.component.outputs.zip outs).map fun (p, r) => ⟨r, p.count.subst σ, loops, true⟩)
  | .seq ns => Node.accessesAll loops ns
  | .parallel i n b | .loop i n b => b.accesses ((i, n) :: loops)
  | .until i n stop b =>
    let inner := (i, n) :: loops
    ⟨stop, 1, inner, false⟩ :: b.accesses inner
  | .copy d s c => [⟨d, c, loops, true⟩, ⟨s, c, loops, false⟩]
  | .select d c a b => ⟨d, 1, loops, true⟩ :: [c, a, b].map (⟨·, 1, loops, false⟩)
  | .gather d buf x => [⟨d, 1, loops, true⟩, ⟨x, 1, loops, false⟩,
      ⟨{ buf := buf }, impl.lengthOf buf, loops, false⟩]
  | .oracle _ ins outs =>
    (ins.map fun (r, c) => ⟨r, c, loops, false⟩) ++ (outs.map fun (r, c) => ⟨r, c, loops, true⟩)
  | .invoke .. => []

def Node.accessesAll (loops : List (String × Size)) : List Node → List Access
  | [] => []
  | n :: ns => n.accesses loops ++ Node.accessesAll loops ns
end

end Accesses

/-- Resolve the named sizes before checking a range. -/
def Implementation.resolveAccess (impl : Implementation) (w : Access) : Access :=
  { w with
    ref := { w.ref with idx := w.ref.idx.mapSizes impl.resolve }
    count := impl.resolve w.count
    loops := w.loops.map fun (v, n) => (v, impl.resolve n) }

/-- The decomposition of an access for the parallel variable `i < n`: the coefficient `c` of `i`, the
rest `b` of the index, and the span `w` of one iteration. `none` if `i` is not linear. -/
def Access.split (w : Access) (i : String) : Option (Size × Size × Size) :=
  let inner := w.loops.map (·.1)
  -- A block needs a uniform span across all iterations being compared.
  if (i :: inner).any (fun j => !w.ref.idx.linearIn j || w.count.mentions j ||
      w.loops.any (fun (_, n) => n.mentions j)) then none else
  let c := w.ref.idx.coef i
  let span := w.loops.foldl (fun s (v, n) => Size.plus s (Size.times (w.ref.idx.coef v) n)) w.count
  let rest := w.ref.idx.terms.filter fun (v, _) => v ≠ i && !inner.contains v
  let b := rest.foldl (fun b (v, c) => Size.plus b (Size.times c (.var v))) w.ref.idx.base
  some (c, b, span)

/-- Two decomposed accesses do not overlap across different iterations. -/
def disjointPair (n : Size) : Size × Size × Size → Size × Size × Size → Bool
  | (c, b, w), (c', b', w') =>
    b'.geq (Size.plus b (Size.times c n)) || b.geq (Size.plus b' (Size.times c' n)) ||
    (c.eqv c' && ((b'.geq (Size.plus b w) && (Size.plus b c).geq (Size.plus b' w')) ||
      (b.geq (Size.plus b' w') && (Size.plus b' c').geq (Size.plus b w))))

/-- Independent iterations may update their own blocks in place. -/
def parallelErrors (i : String) (n : Size) (accesses : List Access) : List String :=
  let (ws, rs) := accesses.partition (·.write)
  let bad := ws.filterMap fun w => match w.split i with
    | none => some s!"parallel {i}: the write to {w.ref.buf} is not linear in {i}"
    | some (c, _, span) =>
      if c.geq span && !c.eqv 0 then none
      else some s!"parallel {i}: the writes to {w.ref.buf} overlap across iterations"
  let pairs := ws.zipIdx.flatMap fun (w, k) => (ws.drop (k + 1)).filterMap fun w' =>
    if w.ref.buf != w'.ref.buf then none else
    match w.split i, w'.split i with
    | some x, some y => if disjointPair n x y then none
      else some s!"parallel {i}: two writes to {w.ref.buf} may overlap"
    | _, _ => none
  if !bad.isEmpty || !pairs.isEmpty then bad ++ pairs else
  ws.flatMap fun w => rs.filterMap fun r =>
    if w.ref.buf != r.ref.buf then none else
    let safe := match w.split i, r.split i with
      | some x@(c, b, _), some y@(d, a, span) =>
        d.geq span && ((c.eqv d && b.eqv a) || disjointPair n x y)
      | _, _ => false
    if safe then none else some s!"parallel {i}: the read from {r.ref.buf} may race with a write"

/-! ### Scopes and names -/

/-- The names that occur more than once. -/
def duplicates (xs : List String) : List String :=
  (xs.filter fun x => xs.count x > 1).eraseDups

section Scope

variable (impl : Implementation)

def checkSize (scope : List String) (what : String) (e : Size) : List String :=
  (e.vars.filter (!scope.contains ·)).eraseDups.map fun x => s!"{what}: unknown size {x}"

/-- The names that may be used as buffers: the declared buffers and `extra` (the buffer
parameters of a subcircuit). -/
def isBuffer (extra : List String) (b : String) : Bool := (impl.buffer? b).isSome || extra.contains b

def checkRef (extra scope : List String) (what : String) (r : Ref) : List String :=
  (if !isBuffer impl extra r.buf then [s!"{what}: unknown buffer {r.buf}"] else []) ++
  checkSize scope what r.idx.base ++
  r.idx.terms.flatMap fun (v, c) =>
    (if scope.contains v then [] else [s!"{what}: unknown index variable {v}"]) ++
    checkSize scope what c

mutual
/-- Scope, arity and disjointness errors of a node. `subs` are the subcircuits it may invoke. -/
def Node.errors (subs : List Subcircuit) (extra scope : List String) : Node → List String
  | .call op ps ins outs =>
    let d := op.component
    let what := s!"call {d.name}"
    (if ps.length ≠ d.params.length then [s!"{what}: {ps.length} sizes for {d.params.length}"]
      else []) ++
    (if ins.length ≠ d.inputs.length then [s!"{what}: wrong number of inputs"] else []) ++
    (if outs.length ≠ d.outputs.length then [s!"{what}: wrong number of outputs"] else []) ++
    ps.flatMap (checkSize scope what) ++ (ins ++ outs).flatMap (checkRef impl extra scope what)
  | .seq ns => Node.errorsAll subs extra scope ns
  | .parallel i n b =>
    checkSize scope s!"parallel {i}" n ++
    (if scope.contains i then [s!"parallel {i}: the variable shadows a name"] else []) ++
    b.errors subs extra (i :: scope) ++
    parallelErrors i (impl.resolve n) (((b.expand subs).accesses impl []).map impl.resolveAccess)
  | .loop i n b =>
    checkSize scope s!"loop {i}" n ++
    (if scope.contains i then [s!"loop {i}: the variable shadows a name"] else []) ++
    b.errors subs extra (i :: scope)
  | .until i m s b =>
    checkSize scope s!"until {i}" m ++ checkRef impl extra (i :: scope) s!"until {i}" s ++
    (if scope.contains i then [s!"until {i}: the variable shadows a name"] else []) ++
    b.errors subs extra (i :: scope)
  | .copy d s c => checkRef impl extra scope "copy" d ++ checkRef impl extra scope "copy" s ++
      checkSize scope "copy" c
  | .select d c a b => [d, c, a, b].flatMap (checkRef impl extra scope "select")
  | .gather d buf x =>
    (if !isBuffer impl extra buf then [s!"gather: unknown buffer {buf}"] else []) ++
    checkRef impl extra scope "gather" d ++ checkRef impl extra scope "gather" x
  | .oracle o ins outs => (ins ++ outs).flatMap fun (r, c) =>
      checkRef impl extra scope s!"oracle {o}" r ++ checkSize scope s!"oracle {o}" c
  | .invoke s sz bufs => match subs.find? (·.name == s) with
    | none => [s!"invoke {s}: unknown or later subcircuit"]
    | some g =>
      (if sz.length ≠ g.sizeParams.length || bufs.length ≠ g.bufParams.length then
        [s!"invoke {s}: wrong number of arguments"] else []) ++
      sz.flatMap (checkSize scope s!"invoke {s}") ++
      bufs.filterMap fun b => if !isBuffer impl extra b then some s!"invoke {s}: unknown buffer {b}"
        else none

def Node.errorsAll (subs : List Subcircuit) (extra scope : List String) : List Node → List String
  | [] => []
  | n :: ns => n.errors subs extra scope ++ Node.errorsAll subs extra scope ns
end

end Scope

namespace Implementation

variable (impl : Implementation)

/-- The errors of a Component and its chosen implementation. -/
def opErrors (op : Op) : List String :=
  let d := op.component
  let what := s!"Component {d.name}"
  let ports := d.inputs ++ d.outputs
  let sizes := [op.impl.cost, d.rand] ++ ports.flatMap fun p => [p.count, p.width]
  (if sizes.any (·.mentionsKappa) then [s!"{what}: a size mentions κ; pass it as a parameter"]
    else []) ++
  (if d.outputs.isEmpty then [s!"{what}: no output"] else []) ++
  (duplicates (d.params ++ ports.map (·.name))).map (s!"{what}: duplicate name " ++ ·) ++
  sizes.flatMap (checkSize d.params what)

/-- One Component name and implementation label name one implementation. -/
def implErrors : List String :=
  let all := impl.algorithms.flatMap (·.body.ops) ++ impl.subcircuits.flatMap (·.body.ops)
  (impl.ops.filterMap fun o =>
    if (all.filter (Op.same o)).any fun o' => o'.component.params != o.component.params ||
        o'.component.inputs != o.component.inputs || o'.component.outputs != o.component.outputs || o'.component.rand != o.component.rand ||
        o'.impl.cost != o.impl.cost
    then some s!"Component {o.component.name}: two different implementations labelled '{o.impl.label}'"
    else none) ++
  (impl.ops.zipIdx.filterMap fun (o, k) =>
    if (impl.ops.take k).any fun o' => o'.component.name == o.component.name && (o'.component.params != o.component.params ||
        o'.component.inputs != o.component.inputs || o'.component.outputs != o.component.outputs || o'.component.rand != o.component.rand)
    then some s!"Component {o.component.name}: two Components with this name have different ports" else none)

/-- The errors of the named sizes: each mentions only `κ` and earlier names. -/
def sizeErrors : List String :=
  (impl.sizes.foldl (fun (acc : List String × List String) (x, d) =>
    (acc.1 ++ checkSize acc.2 s!"size {x}" d, x :: acc.2)) ([], [])).1

/-- All errors. -/
def errors : List String :=
  let sizeNames := impl.sizes.map (·.1)
  (duplicates (sizeNames ++ impl.buffers.map (·.name))).map ("duplicate name " ++ ·) ++
  impl.implErrors ++
  (duplicates (impl.subcircuits.map (·.name))).map ("duplicate subcircuit " ++ ·) ++
  (duplicates (impl.algorithms.map (·.name))).map ("duplicate algorithm " ++ ·) ++
  impl.sizeErrors ++
  impl.ops.flatMap opErrors ++
  impl.buffers.flatMap (fun b => checkSize sizeNames s!"buffer {b.name}" b.length ++
    checkSize sizeNames s!"buffer {b.name}" b.width) ++
  (impl.subcircuits.zipIdx.flatMap fun (g, k) =>
    g.body.errors impl (impl.subcircuits.take k) g.bufParams (g.sizeParams ++ sizeNames) |>.map
      (s!"subcircuit {g.name}: " ++ ·)) ++
  impl.algorithms.flatMap fun a =>
    (a.inputs ++ a.outputs).filterMap (fun b =>
      if (impl.buffer? b).isNone then some s!"algorithm {a.name}: unknown buffer {b}" else none) ++
    (let errs := a.body.errors impl impl.subcircuits [] sizeNames
     -- Two distinct parameters may name the same buffer at a call site.
     let errs := if impl.subcircuits.isEmpty || !errs.isEmpty then errs
                 else (impl.body a).errors impl [] [] sizeNames
     errs.map (s!"algorithm {a.name}: " ++ ·))

/-- No rule is violated. -/
def Valid : Prop := impl.errors = []

instance : Decidable impl.Valid := inferInstanceAs (Decidable (_ = _))

end Implementation

end SigabaNeo.Circuit
