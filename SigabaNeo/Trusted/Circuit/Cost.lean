import SigabaNeo.Trusted.Circuit.Circuit

/-!
# Cost metrics

Three metrics of an algorithm (`docs/CIRCUIT.md`), all computed from the circuit and the costs of
the implementations it calls. A submission declares none of them.

| metric | meaning |
| --- | --- |
| work `W` | the circuit's steps: Component costs plus glue |
| latency `L` | the length of the sequential part when parallel iterations run at once |
| Component sum `S` | the sum, over the Component call sites, of the cost at the sizes actually passed |

Each metric is a size expression in `κ` (`Metrics`), and its order `Θ(κ^d (log₂ κ)^e)` is
`Size.order`, proved sound by `Size.order_sound`. The exponent of `log κ` is kept, so `N²` and
`N log N` products have different orders.

**Rules.**

| node | `W` | `L` |
| --- | --- | --- |
| `call` | implementation cost + glue | implementation cost + glue |
| `seq` | sum | sum |
| `parallel i n` | `n` · (body + round glue) | body + round glue |
| `loop i n` | `n` · (body + round glue) | `n` · (body + round glue) |
| `until i m` | `m` · (body + round glue) | `m` · (body + round glue) |
| `copy`, `select`, `gather`, `oracle` | glue | glue |

A body whose sizes depend on the loop variable `i` is charged at its worst round: `i` is replaced
by `n`. Every operation of the size language is monotone, so this bounds every round.

**Glue** is the work of a circuit outside the Components; it is always charged, so computation cannot
move to the glue for free. It is priced as if each buffer were a tape laid out element after
element.

| glue | cost |
| --- | --- |
| Component call | the bits of its inputs and outputs |
| `copy`, `select` | the bits moved |
| `gather` | the whole buffer: a machine needs that long to reach any element |
| `oracle` | the bits of the query and the answer |
| a round of `loop`, `parallel`, `until` | `1` for the counter, plus the head moves of every reference in the body: twice the coefficient of the loop variable times the element width (forward, and back at the end of the loop), or the whole buffer when the variable is not linear in the index |

A binary counter's increment and zero test cost `O(1)` amortized per round, and initializing it to
`n` costs `⌈log₂ n⌉ ≤ n`, which the `n` rounds absorb; charging `⌈log₂ n⌉` per round would
overcharge and create `log log κ` terms that have no order in the language.

The Component sum `S` substitutes the sizes actually passed, so a Component that looks cheap by its declared
cost but receives a huge input is charged for it. The size of Component machines is not one of W/L/S:
one machine reads its sizes from its input, so its table is a constant. It does enter
`Program.cost`, the cost of attackers and reductions, through the description length.
-/

namespace SigabaNeo.Circuit

namespace Size

/-- `a + b`, dropping zero constants. -/
def plus (a b : Size) : Size :=
  if a == .const 0 then b else if b == .const 0 then a else .add a b

/-- `a b`, dropping unit constants. -/
def times (a b : Size) : Size :=
  if a == .const 0 || b == .const 0 then .const 0
  else if a == .const 1 then b else if b == .const 1 then a else .mul a b

/-- The sum of a list. -/
def sum (xs : List Size) : Size := xs.foldl plus (.const 0)

end Size

/-- Three metrics, as size expressions in `κ`. -/
structure Metrics where
  work : Size
  latency : Size
  componentSum : Size
  deriving Repr, Inhabited, BEq

/-- The orders of the metrics, when certified. -/
structure Orders where
  work : Option Rate
  latency : Option Rate
  componentSum : Option Rate
  deriving Repr, Inhabited, BEq, DecidableEq

def Metrics.orders (m : Metrics) : Orders := ⟨m.work.order, m.latency.order, m.componentSum.order⟩

namespace Implementation

variable (impl : Implementation)

/-- Element width of a buffer, with named sizes resolved. -/
def widthOf (b : String) : Size := impl.resolve ((impl.buffer? b).map (·.width) |>.getD 0)

/-- Length of a buffer, with named sizes resolved. -/
def lengthOf (b : String) : Size := impl.resolve ((impl.buffer? b).map (·.length) |>.getD 0)

/-- The cost of the chosen implementation at the sizes of a call. -/
def callCost (op : Op) (ps : List Size) : Size :=
  impl.resolve (op.impl.cost.subst (substOf (op.component.params.zip ps)))

/-- The bits of the ports of a call. -/
def callGlue (op : Op) (ps : List Size) : Size :=
  let d := op.component
  let σ := substOf (d.params.zip ps)
  Size.sum ((d.inputs ++ d.outputs).map fun p =>
    impl.resolve (Size.times (p.count.subst σ) (p.width.subst σ)))

end Implementation

/-- The coefficient of `v` in an index. -/
def Index.coef (x : Index) (v : String) : Size :=
  Size.sum (x.terms.filterMap fun (u, c) => if u = v then some c else none)

/-- Whether `v` occurs only as a term with a coefficient free of `v`. -/
def Index.linearIn (x : Index) (v : String) : Bool :=
  !x.base.mentions v && x.terms.all fun (_, c) => !c.mentions v

mutual
/-- The references of a node whose heads move with the loops: every reference except the
buffer read by `gather`, which is charged in full. -/
def Node.refs : Node → List Ref
  | .call _ _ ins outs => ins ++ outs
  | .seq ns => Node.refsAll ns
  | .parallel _ _ b | .loop _ _ b => b.refs
  | .until _ _ s b => s :: b.refs
  | .copy d s _ => [d, s]
  | .select d c a b => [d, c, a, b]
  | .gather d _ x => [d, x]
  | .oracle _ ins outs => (ins ++ outs).map (·.1)
  | .invoke .. => []

def Node.refsAll : List Node → List Ref
  | [] => []
  | n :: ns => n.refs ++ Node.refsAll ns
end

section Costs

variable (impl : Implementation)

/-- The glue of one round of a loop over `v < n` with body `b`. -/
def roundGlue (v : String) (_n : Size) (b : Node) : Size :=
  Size.sum ((1 : Size) :: b.refs.map fun r =>
    let w := impl.widthOf r.buf
    if r.idx.linearIn v then Size.times 2 (Size.times (impl.resolve (r.idx.coef v)) w)
    else Size.times (impl.lengthOf r.buf) w)

/-- The glue of a node that is not a loop. -/
def leafGlue : Node → Size
  | .call d ps _ _ => impl.callGlue d ps
  | .copy d _ c => Size.times (impl.resolve c) (impl.widthOf d.buf)
  | .select d c a b => Size.sum [impl.widthOf d.buf, impl.widthOf c.buf, impl.widthOf a.buf,
      impl.widthOf b.buf]
  | .gather d buf x => Size.sum [Size.times (impl.lengthOf buf) (impl.widthOf buf),
      impl.widthOf x.buf, impl.widthOf d.buf]
  | .oracle _ ins outs => Size.sum ((ins ++ outs).map fun (r, c) =>
      Size.times (impl.resolve c) (impl.widthOf r.buf))
  | _ => 0

/-- The Component cost of a node that is not a loop. -/
def leafCost : Node → Size
  | .call d ps _ _ => impl.callCost d ps
  | _ => 0

mutual
/-- Work `W`. -/
def Node.work : Node → Size
  | .seq ns => Node.workAll ns
  | .parallel i n b | .loop i n b =>
    let n := impl.resolve n
    Size.times n ((Size.plus b.work (roundGlue impl i n b)).subst1 i n)
  | .until i m s b =>
    let m := impl.resolve m
    Size.times m ((Size.plus b.work (roundGlue impl i m (.seq [b, .copy s s 1]))).subst1 i m)
  | n => Size.plus (leafCost impl n) (leafGlue impl n)

def Node.workAll : List Node → Size
  | [] => 0
  | n :: ns => Size.plus n.work (Node.workAll ns)
end

mutual
/-- Latency `L`. -/
def Node.latency : Node → Size
  | .seq ns => Node.latencyAll ns
  | .parallel i n b =>
    let n := impl.resolve n
    (Size.plus b.latency (roundGlue impl i n b)).subst1 i n
  | .loop i n b =>
    let n := impl.resolve n
    Size.times n ((Size.plus b.latency (roundGlue impl i n b)).subst1 i n)
  | .until i m s b =>
    let m := impl.resolve m
    Size.times m ((Size.plus b.latency (roundGlue impl i m (.seq [b, .copy s s 1]))).subst1 i m)
  | n => Size.plus (leafCost impl n) (leafGlue impl n)

def Node.latencyAll : List Node → Size
  | [] => 0
  | n :: ns => Size.plus n.latency (Node.latencyAll ns)
end

mutual
/-- The Component call sites, each with the cost at the sizes passed (loop variables at their worst). -/
def Node.sites : Node → List (Op × Size)
  | .call d ps _ _ => [(d, impl.callCost d ps)]
  | .seq ns => Node.sitesAll ns
  | .parallel i n b | .loop i n b | .until i n _ b =>
    b.sites.map fun (x, c) => (x, c.subst1 i (impl.resolve n))
  | _ => []

def Node.sitesAll : List Node → List (Op × Size)
  | [] => []
  | n :: ns => n.sites ++ Node.sitesAll ns
end

mutual
/-- An upper bound on the coins a node reads: the random bits of every call, every loop at its
full count. -/
def Node.coins : Node → Size
  | .call op ps _ _ => impl.resolve (op.component.rand.subst (substOf (op.component.params.zip ps)))
  | .seq ns => Node.coinsAll ns
  | .parallel i n b | .loop i n b | .until i n _ b =>
    let n := impl.resolve n
    Size.times n (b.coins.subst1 i n)
  | _ => 0

def Node.coinsAll : List Node → Size
  | [] => 0
  | n :: ns => Size.plus n.coins (Node.coinsAll ns)
end

/-- The metrics of a node of an expanded circuit. -/
def Node.metrics (n : Node) : Metrics :=
  ⟨n.work impl, n.latency impl, Size.sum ((n.sites impl).map (·.2))⟩

end Costs

namespace Implementation

variable (impl : Implementation)

/-- The metrics of an algorithm. -/
def metrics (a : Algorithm) : Metrics := (impl.body a).metrics impl

/-- The metrics and their orders, for every algorithm. -/
def report : List (String × Metrics × Orders) :=
  impl.algorithms.map fun a => let m := impl.metrics a; (a.name, m, m.orders)

end Implementation

/-! ### Packing orders into one number

The library computes the metrics and leaves their priority to the user. A harness that needs a
single number, such as NanoClimb, should compare the orders lexicographically in the order of
its priorities. `pack` places each component in its own two decimal digits, capped at `99` so a
lower component never overflows into a higher one. It is not a weighted sum, which an optimizer
could exploit. Lexicographic comparison rejects any change that worsens a higher metric, even by
a `log κ` factor, for a large gain in a lower one. -/

/-- Each `(d, e)` in two digits each, in the order given; smaller is better. An uncertified order
packs as `99` in every digit. -/
def pack (rs : List (Option Rate)) : ℕ :=
  rs.foldl (fun acc r => match r with
    | some r => acc * 10000 + min r.d 99 * 100 + min r.e 99
    | none => acc * 10000 + 9999) 0

end SigabaNeo.Circuit
