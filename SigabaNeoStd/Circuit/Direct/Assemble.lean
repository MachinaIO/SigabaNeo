import SigabaNeoStd.Circuit.Direct.Count

/-!
# Wiring an expanded algorithm into one NAND circuit

In addition to the algorithm inputs, the net takes a separate region for
each draw and each oracle reply. It exposes the query payloads and the
individual validity bits alongside the result. The caller supplies replies
in protocol order. This is an open circuit, with no oracle implemented by
the net. Materializing it is optional, and proportional to the unrolled
program. The compact cost interpreter works independently of materialization.
-/
namespace SigabaNeo.Circuit.Direct
open Block
set_option autoImplicit false

def extent (xs : List Slice) := (xs.map Slice.size).sum

abbrev Locations := String → Nat → Nat → Pin

def loadPins (m : Locations) (ss : List Slice) (tail : Route := literal 0) : Route :=
  ss.foldr (fun s a => append s.size
    (fun j => m s.buf (s.start+j/s.width) (j%s.width)) a) tail

def savePins (m : Locations) (ss : List Slice) (base : Nat) : Locations :=
  (ss.foldl (fun (a,n) s =>
    (fun b i j => if b = s.buf ∧ s.start ≤ i ∧ i < s.start+s.count then
      if j < s.width then Pin.input (n+(i-s.start)*s.width+j) else .lit false
     else a b i j, n+s.size)) (m,base)).1

def Stage.fresh : Stage → Nat
  | .logic _ _ n _ => n
  | .query _ _ os => extent os

/-- Public positions in the input and output word of an open circuit. -/
inductive PortMap where
  | coins (start count : Nat)
  | valid (index : Nat)
  | oracle (name : String) (queryStart querySize replyStart replySize : Nat)
  deriving Repr, BEq

structure Layout where
  memory : Locations
  next : Nat
  external : Nat
  extra : Nat
  outgoing : Route
  ports : List PortMap

def Layout.step (s : Layout) : Stage → Layout × Block
  | .logic ins outs n k =>
    let route := loadPins s.memory ins (append n (pins s.external) (literal 0))
    let checks := if k.valid.isSome then [PortMap.valid s.extra] else []
    let coins := if n = 0 then [] else [PortMap.coins s.external n]
    let next := { memory := savePins s.memory outs (s.next+1)
                  next := s.next+1+extent outs
                  external := s.external+n
                  extra := s.extra+checks.length
                  outgoing := append s.extra s.outgoing (pins s.next)
                  ports := s.ports ++ checks ++ coins : Layout }
    -- A rejected call consumes no coins. Predicate inputs end before the draw.
    let predicate := via (loadPins s.memory ins) (k.valid.getD (constant 1))
    (next, pair s.next (wire 0) (pair 1 predicate (via route k.data)))
  | .query name ins outs =>
    let req := loadPins s.memory ins
    let next := { s with memory := savePins s.memory outs s.external
                         external := s.external+extent outs
                         extra := s.extra+extent ins
                         outgoing := append s.extra s.outgoing req
                         ports := s.ports ++ [.oracle name s.extra (extent ins) s.external (extent outs)] }
    (next, wire 0)

theorem Layout.step_work (s : Layout) (a : Stage) : (s.step a).2.work = a.work := by
  cases a with
  | logic ins outs n k =>
    change 0 + ((0 + (k.valid.getD (constant 1)).work) + (0 + k.data.work)) = k.work
    simp only [Nat.zero_add]
    exact k.block_exact
  | query => rfl

def connect (outs : List Slice) (s : Layout) : List Stage → Layout × Block
  | [] =>
    -- Auxiliary port indices already include the result prefix.
    (s, wires fun i => if i < extent outs then loadPins s.memory outs (literal 0) i
      else s.outgoing i)
  | a :: as =>
    let (t,b) := s.step a
    let (u,c) := connect outs t as
    (u,seq b c)

theorem connect_work (os : List Slice) (s : Layout) (as : List Stage) :
    (connect os s as).2.work = (as.map Stage.work).sum := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    change (s.step a).2.work + (connect os (s.step a).1 as).2.work =
      a.work + (as.map Stage.work).sum
    rw [s.step_work, ih]

mutual
def unroll (c : Context) : Node → Except String (List Stage)
  | .seq ns => unrollAll c ns
  | .parallel i n b | .loop i n b => do
    return (← (List.range (n.eval c.κ c.env)).mapM fun j =>
      unroll {c with env := bindVar c.env i j} b).flatten
  | .until .. => throw "data-dependent stop requires a concrete run"
  | a => do return [← c.lower a]

def unrollAll (c : Context) : List Node → Except String (List Stage)
  | [] => return []
  | a :: as => do return (← unroll c a) ++ (← unrollAll c as)
end

structure Assembly (c : Context) (body : Node) where
  n : Nat
  m : Nat
  ports : List PortMap
  block : Block
  billed : count c body = .ok block.work

namespace Assembly
variable {c : Context} {body : Node}

def net (a : Assembly c body) := a.block.toNet a.n a.m

theorem exact (a : Assembly c body) : count c body = .ok a.net.schedule.count := by
  rw [net, toNet_exact, a.billed]

theorem output (a : Assembly c body) (x : BitVec a.n) (i : Nat) (hi : i < a.m) :
    (a.net.eval x).getLsbD i = a.block.run x.getLsbD i :=
  a.block.toNet_correct _ _ x i hi
end Assembly

def regions (c : Context) (names : List String) : Except String (List Slice) :=
  names.mapM fun b => do
    let some a := c.g.buffer? b | throw s!"missing buffer {b}"
    c.slice {buf := b} (a.length.eval c.κ c.env)

/-- Refuse a discrepancy between compact counting and unrolled wiring.
The comparison is on stage costs, with no expansion of the gate list. -/
def assemble (c : Context) (a : Algorithm) : Except String (Assembly c (c.g.body a)) := do
  let ins ← regions c a.inputs
  let outs ← regions c a.outputs
  let stages ← unroll c (c.g.body a)
  let n := extent ins + (stages.map Stage.fresh).sum
  let start : Layout := ⟨savePins (fun _ _ _ => .lit false) ins 0,
    n,extent ins,extent outs,literal 0,[]⟩
  let p := connect outs start stages
  match h : count c (c.g.body a) with
  | .error e => throw e
  | .ok w =>
    if hw : w = (stages.map Stage.work).sum then
      return ⟨n,p.1.extra,p.1.ports,p.2,by rw [h,hw,← connect_work outs start]⟩
    else throw "compact count differs from assembled stages"

end SigabaNeo.Circuit.Direct
