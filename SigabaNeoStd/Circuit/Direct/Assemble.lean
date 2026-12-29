import SigabaNeoStd.Circuit.Direct.Program

/-!
# Wiring an expanded algorithm into one NAND circuit

In addition to the algorithm inputs, the net takes a separate region for
each draw and each oracle reply. It exposes the query payloads and the
individual validity bits alongside the result. The caller supplies replies
in protocol order. A gated port consumes no input and performs no check
when its enable output is false. Its reserved slots are then don't-cares.
This is an open circuit, with no oracle implemented by
the net. Materializing it is optional, and proportional to the unrolled
program. The net preserves the exact gate count of the submitted plan.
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
  | .enter | .advance .. | .leave => 0

/-- The typed network can also be constructed by hand. Reject incomplete
or underflowing control scopes before assigning physical pins. -/
def balancedScopes : Nat → List Stage → Bool
  | n, [] => n == 0
  | n, .enter :: rest => balancedScopes (n+1) rest
  | n, .advance .. :: rest => n != 0 && balancedScopes n rest
  | n, .leave :: rest => n != 0 && balancedScopes (n-1) rest
  | n, _ :: rest => balancedScopes n rest

/-- Public positions in the input and output word of an open circuit. -/
inductive PortMap where
  | coins (start count : Nat)
  | valid (index : Nat)
  | oracle (name : String) (queryStart querySize replyStart replySize : Nat)
  | gated (enable : Nat) (event : PortMap)
  deriving Repr, BEq

structure SavedPins where
  enable : Pin
  memory : Locations

def bankSlice (p : String × Bank) : Slice := ⟨p.1,0,p.2.count,p.2.width⟩

def bankWires (f : SavedPins) (m : Locations) : Banks → Block
  | [] => constant 0
  | a :: bs =>
    let r := bankSlice a
    let route := append 1 (fun _ => f.enable) (loadPins m [r] (loadPins f.memory [r]))
    pair r.size (via route a.2.block) (bankWires f m bs)

theorem bankWires_work (f : SavedPins) (m : Locations) (bs : Banks) :
    (bankWires f m bs).work = (bankSchedule bs).count := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    change (0 + a.2.block.work) + (bankWires f m bs).work =
      a.2.block.work + (bankSchedule bs).count
    rw [Nat.zero_add,ih]

structure Layout where
  memory : Locations
  next : Nat
  external : Nat
  extra : Nat
  outgoing : Route
  ports : List PortMap
  frames : List SavedPins := []

def Layout.top (s : Layout) := s.frames.headD ⟨.lit true,s.memory⟩

/-- Expose one shared enable bit for the events of this phase. It is
protocol metadata, never part of the oracle payload or algorithm output. -/
def Layout.guardPorts (s : Layout) (used : Bool) : Layout × (PortMap → PortMap) :=
  if s.frames.isEmpty || !used then (s,id) else
    ({s with extra := s.extra + 1
             outgoing := append s.extra s.outgoing (fun _ => s.top.enable)}, .gated s.extra)

def Layout.stopPort (s : Layout) (stop : Option Slice) : Layout :=
  if stop.isSome then s else
    let (a,tag) := s.guardPorts true
    {a with extra := a.extra + 1
            ports := a.ports ++ [tag (.valid a.extra)]
            outgoing := append a.extra a.outgoing (literal 0)}

def Layout.step (s : Layout) : Stage → Layout × Block
  | .logic ins outs n k =>
    let (s,tag) := s.guardPorts (k.valid.isSome || n != 0)
    let route := loadPins s.memory ins (append n (pins s.external) (literal 0))
    let checks := if k.valid.isSome then [PortMap.valid s.extra] else []
    let coins := if n = 0 then [] else [PortMap.coins s.external n]
    let next := { memory := savePins s.memory outs (s.next+1)
                  next := s.next+1+extent outs
                  external := s.external+n
                  extra := s.extra+checks.length
                  outgoing := append s.extra s.outgoing (pins s.next)
                  frames := s.frames
                  ports := s.ports ++ (checks ++ coins).map tag : Layout }
    -- A rejected call consumes no coins. Predicate inputs end before the draw.
    let predicate := via (loadPins s.memory ins) (k.valid.getD (constant 1))
    (next, pair s.next (wire 0) (pair 1 predicate (via route k.data)))
  | .query name ins outs =>
    let (s,tag) := s.guardPorts true
    let req := loadPins s.memory ins
    let next := { s with memory := savePins s.memory outs s.external
                         external := s.external+extent outs
                         extra := s.extra+extent ins
                         outgoing := append s.extra s.outgoing req
                         ports := s.ports ++ [tag (.oracle name s.extra (extent ins) s.external (extent outs))] }
    (next, wire 0)
  | .enter =>
    ({s with frames := ⟨s.top.enable,s.memory⟩ :: s.frames}, wire 0)
  | .advance stop next bs =>
    let s := s.stopPort stop
    let f := s.top
    let route := append 1 (fun _ => f.enable) (loadPins s.memory stop.toList)
    let logic := pair 1 (via route next.block) (bankWires f s.memory bs)
    let slices := bs.map bankSlice
    let committed := savePins f.memory slices (s.next+1)
    ({s with memory := committed
             next := s.next+1+extent slices
             frames := ⟨.input s.next,committed⟩ :: s.frames.tail},
      pair s.next (wire 0) logic)
  | .leave =>
    ({s with memory := s.top.memory, frames := s.frames.tail}, wire 0)

theorem Layout.step_work (s : Layout) (a : Stage) : (s.step a).2.work = a.work := by
  cases a with
  | logic ins outs n k =>
    change 0 + ((0 + (k.valid.getD (constant 1)).work) + (0 + k.data.work)) = k.work
    simp only [Nat.zero_add]
    exact k.block_exact
  | query | enter | leave => rfl
  | advance stop next bs =>
    let t := s.stopPort stop
    change 0 + ((0 + next.block.work) + (bankWires t.top t.memory bs).work) =
      next.block.work + (bankSchedule bs).count
    rw [bankWires_work,Nat.zero_add,Nat.zero_add]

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

structure Assembly (plan : Plan) where
  n : Nat
  m : Nat
  ports : List PortMap
  block : Block
  billed : plan.work = block.work

namespace Assembly
variable {plan : Plan}

def net (a : Assembly plan) := a.block.toNet a.n a.m

theorem exact (a : Assembly plan) : plan.work = a.net.schedule.count := by
  rw [net, toNet_exact, a.billed]

theorem output (a : Assembly plan) (x : BitVec a.n) (i : Nat) (hi : i < a.m) :
    (a.net.eval x).getLsbD i = a.block.run x.getLsbD i :=
  a.block.toNet_correct _ _ x i hi
end Assembly

def regions (c : Context) (names : List String) : Except String (List Slice) :=
  names.mapM fun b => do
    let some a := c.g.buffer? b | throw s!"missing buffer {b}"
    c.slice {buf := b} (a.length.eval c.κ c.env)

/-- Connect the phases of this network. Its header supplies only buffer shapes. -/
def assemble (g : Implementation) (κ : Nat) (a : Algorithm) (plan : Plan) :
    Except String (Assembly plan) := do
  let c : Context := ⟨g,κ,g.sizeEnv κ⟩
  let ins ← regions c a.inputs
  let outs ← regions c a.outputs
  let ⟨stages,h⟩ ← c.routeAll plan.phases
  unless balancedScopes 0 stages do throw "unbalanced enable scopes"
  let n := extent ins + (stages.map Stage.fresh).sum
  let start : Layout := ⟨savePins (fun _ _ _ => .lit false) ins 0,
    n,extent ins,extent outs,literal 0,[],[]⟩
  let p := connect outs start stages
  return ⟨n,p.1.extra,p.1.ports,p.2,plan.work_exact.trans
    (h.symm.trans (connect_work outs start stages).symm)⟩

end SigabaNeo.Circuit.Direct
