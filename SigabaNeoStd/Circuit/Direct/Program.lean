import SigabaNeo.Trusted.Circuit.Plan
import SigabaNeoStd.Circuit.Direct.Gather

/-! Optional physical layout of the phases of a submitted network.
The component library is never queried to reconstruct a submitted block. -/
namespace SigabaNeo.Circuit.Direct
open Block

structure Slice where
  buf : String
  start : Nat
  count : Nat
  width : Nat

def Slice.size (s : Slice) := s.count * s.width

inductive Stage where
  | logic (ins outs : List Slice) (coins : Nat) (body : Kernel)
  | query (name : String) (ins outs : List Slice)
  | enter
  | advance (stop : Option Slice) (next : Enable) (banks : Banks)
  | leave

def Stage.work : Stage → Nat
  | .logic _ _ _ k => k.work
  | .advance _ next bs => next.block.work + (bankSchedule bs).count
  | .enter | .leave | .query .. => 0

structure Context where
  g : Implementation
  κ : Nat
  env : String → Nat

def Context.slice (c : Context) (r : Ref) (n : Nat) : Except String Slice := do
  let some b := c.g.buffer? r.buf | throw s!"missing buffer {r.buf}"
  let start := r.idx.eval c.κ c.env
  unless start+n ≤ b.length.eval c.κ (c.g.sizeEnv c.κ) do throw s!"overrun in {r.buf}"
  return ⟨r.buf,start,n,b.width.eval c.κ c.env⟩

def Context.port (c : Context) (e : String → Nat) (p : Port) (r : Ref) :
    Except String Slice := do
  let s ← c.slice r (p.count.eval 0 e)
  unless s.width = p.width.eval 0 e do throw s!"port width mismatch in {r.buf}"
  return s

/-- Materialization requires the ports to fit the fixed wire layout. The
execution semantics also covers exceptions, including missing ports. -/
def Context.route (c : Context) : (phase : Phase) →
    Except String {a : Stage // a.work = phase.work}
  | .logic e sizes ins outs src dst n k => do
    let c := {c with env := e}
    unless src.length = ins.length ∧ dst.length = outs.length do throw "arity mismatch"
    let read ← (ins.zip src).mapM fun (p,r) => c.port sizes p r
    let write ← (outs.zip dst).mapM fun (p,r) => c.port sizes p r
    return ⟨.logic read write n k, (Phase.logic_work ..).symm⟩
  | .copy e d r n => do
    let c := {c with env := e}
    let a ← c.slice r n
    let b ← c.slice d n
    unless a.width = b.width do throw "copy width mismatch"
    return ⟨.logic [a] [b] 0 ⟨wire 0,none⟩,rfl⟩
  | .select e d cond a b w test choice => do
    let c := {c with env := e}
    let x ← c.slice cond 1
    let y ← c.slice a 1
    let z ← c.slice b 1
    let o ← c.slice d 1
    unless y.width = w ∧ z.width = w ∧ o.width = w do throw "select width mismatch"
    let bit := via (append x.width (pins 0) (literal 0)) test
    let k : Kernel := ⟨seq (pair 1 bit (wire x.width)) choice,none⟩
    return ⟨.logic [x,y,z] [o] 0 k, by
      change (0 + test.work + 0 + choice.work) + 0 = test.work + choice.work
      simp⟩
  | .query e name ins outs => do
    let c := {c with env := e}
    let xs ← ins.mapM fun (r,n) => c.slice r (n.eval c.κ e)
    let ys ← outs.mapM fun (r,n) => c.slice r (n.eval c.κ e)
    return ⟨.query name xs ys,rfl⟩
  | .enter => return ⟨.enter,rfl⟩
  | .advance e stop next bs => do
    unless (bs.map Prod.fst).Nodup do throw "duplicate control bank"
    for (name,b) in bs do
      let target ← c.slice {buf := name} b.count
      let some decl := c.g.buffer? name | throw s!"missing bank {name}"
      unless b.width = target.width && b.count = decl.length.eval c.κ c.env do
        throw s!"bank shape mismatch in {name}"
    -- A stop port that is publicly out of bounds rejects only a live round.
    let port := ({c with env := e}.slice stop 1).toOption
    return ⟨.advance port next bs,rfl⟩
  | .leave => return ⟨.leave,rfl⟩
  | .reject => throw "no wire layout for rejection"

def Context.routeAll (c : Context) : (ps : List Phase) →
    Except String {as : List Stage // (as.map Stage.work).sum = (ps.map Phase.work).sum}
  | [] => pure ⟨[],rfl⟩
  | p :: ps => do
    let ⟨a,ha⟩ ← c.route p
    let ⟨as,hs⟩ ← c.routeAll ps
    return ⟨a :: as, by simp only [List.map_cons,List.sum_cons,ha,hs]⟩

end SigabaNeo.Circuit.Direct
