import ExpLUT.PEPipeline
import PE.ExpLUT.Practical.IR.Walk

/-! Compile the same bounded branch programs as the two-row evaluator
to the four-edge dense grid schedule and its concrete launch packet ABI. -/
namespace ExpLUT
open ExpLUTIR.Micro
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1600000

def irGrid (tau : Nat) (online : Bool) (t e : Nat) :
    {i j : State} → ExpLUTIR.Micro.Work i j → Option Action
  | _,_,.permute _ => some (.grid (.switch t e) (if online then 2*tau else 2*(2*tau)))
  | _,_,.decompose => some (.grid (.digits t e) (tau*(2*tau)))
  | _,_,.project _ => some (.grid (.mul t e) ((if online then 2*tau else 2*(2*tau))*tau))
  | _,_,.accumulate _ => some (.grid (.product t e) (if online then 2*tau else 2*(2*tau)))
  | _,_,.save => if online then none else some (.host (.saveBranch t))
  | _,_,.helper _ => some (.grid (.helper t e) (if online then 2*tau else 2*(2*tau)))

def irSteps (tau : Nat) (online : Bool) (t field : Nat) : List Action :=
  (List.range 4).flatMap (fun e =>
    ((node 2 2 field (by decide) e).code.list (L:=ExpLUTIR.Micro.Work)
      (irGrid tau online t e)).filterMap id) ++
  [.grid (.lut t) (if online then 2*tau else 2*(2*tau))]

theorem ir_steps (tau : Nat) (online : Bool) (t field : Nat) :
    irSteps tau online t field = evalStep tau online t := by
  cases online <;> rfl

open ExpLUT.Dense

def irPkg {e : Nat} : Edge e → Nat
  | .read a | .child _ _ a => a

def irShift {e : Nat} : Edge e → Nat
  | .read _ => 0
  | .child _ s _ => s

def irParent {e : Nat} (base : Nat) (b : Nat → Nat) : Edge e → Nat
  | .read _ => base
  | .child i _ _ => b i.val

/-- Branch three extends branch one. Branch two and one reuse the
same initial product. Column addresses are in units of entire rows. -/
theorem ir_parameters (e : Fin 4) (a z : Nat) (b : Nat → Nat) :
    let x := node 2 2 a (by decide) e.val
    let d := if e.val = 3 then 2 else e.val
    irPkg x = (if e.val = 0 then a else d+1) ∧ irShift x = d ∧
    irParent z b x = if e.val ≠ 0 then b (e.val-d) else z := by
  rcases e with ⟨_|_|_|_|e,h⟩ <;> first | omega | norm_num [node,irParent,irPkg,irShift]

open Lachesis Lachesis.Front Replay

def decStage : Stage → Bool
  | .dec => true
  | _ => false

def irBank (p : Layout) (s : Shape) (u : Bool) (e : Nat) :=
  if u then p.online + (1+e)*row s else p.branches + e*matrix s

def irRoute (p : Layout) (s : Shape) (u : Bool) (t e : Nat) :=
  if u then p.online + 5*row s else gate p s t e

def irPrior (p : Layout) (s : Shape) (u : Bool) (t : Nat) :=
  if u then p.online else if t = 0 then pkInit p s else ExpLUT.Dense.output p s (t-1)

/-- Byte addresses for a read or routed child. The parent handle
controls the source, including the two-hop branch. -/
theorem ir_switch (p : Layout) (s : Shape) (stage : Stage) (m : Bytes)
    (t a : Nat) (e : Fin 4) :
    let u := decStage stage
    let x := node 2 2 a (by decide) e.val
    let src := irParent (irPrior p s u t) (irBank p s u) x
    packet p s stage m (.switch t e) =
      some (.switch,[p.cfg,src,irRoute p s u t e,1+8*irShift x]) := by
  dsimp only
  have hg := ir_parameters e a (irPrior p s (decStage stage) t) (irBank p s (decStage stage))
  rw [hg.2.1,hg.2.2]
  cases stage <;> rfl

theorem ir_digit (p : Layout) (s : Shape) (stage : Stage) (m : Bytes) (t : Nat) (e : Fin 4) :
    packet p s stage m (.digits t e) = some (.digits,[p.cfg,gate p s t e,p.scratch]) := by
  cases stage <;> rfl

theorem ir_multiply (p : Layout) (s : Shape) (stage : Stage) (m : Bytes) (t : Nat) (e : Fin 4)
    (a : Nat) (read : readNat (snapshot p.heap m) (p.key+4+4*t) 4 = some a) (bound : a < 2) :
    let u := decStage stage
    let x := node 2 2 a (by decide) e.val
    let ct := if u then p.ct else 0
    let dst := if u then irBank p s u e else gate p s t e + matrix s
    packet p s stage m (.mul t e) = some (.mul,[p.cfg,p.pk,ct,p.scratch,irPkg x]) ∧
    packet p s stage m (.product t e) = some (.product,[p.cfg,p.pk,ct,p.scratch,
      irRoute p s u t e,dst,irPkg x]) := by
  dsimp only
  rw [(ir_parameters e a 0 id).1]
  have hb : a ≤ 1 := by omega
  cases stage <;> by_cases h : e.val = 0 <;>
    simp [packet,decStage,irBank,irRoute,h,read,guard,hb]
theorem ir_helper (p : Layout) (s : Shape) (stage : Stage) (m : Bytes)
    (t a : Nat) (e : Fin 4) :
    let u := decStage stage
    let d := irShift (node 2 2 a (by decide) e.val)
    let src := if u then ctInit p s + d*row s else pkInit p s + d*matrix s
    packet p s stage m (.helper t e) =
      some (.helper,[p.cfg,src,gate p s t e + matrix s,irBank p s u e,u.toNat]) := by
  dsimp only
  rw [(ir_parameters e a 0 id).2.1]
  cases stage <;> rfl

theorem ir_lut (p : Layout) (s : Shape) (stage : Stage) (m : Bytes) (t : Nat) :
    let u := decStage stage
    packet p s stage m (.lut t) =
      some (.lut,[p.cfg,p.key,t,if u then 0 else p.branches,if u then irBank p s u 0 else 0,
        if u then p.online else ExpLUT.Dense.output p s t]) := by
  cases stage <;> rfl

#print axioms ir_steps
#print axioms ir_parameters
#print axioms ir_switch
#print axioms ir_digit
#print axioms ir_multiply
#print axioms ir_helper
#print axioms ir_lut

end ExpLUT
