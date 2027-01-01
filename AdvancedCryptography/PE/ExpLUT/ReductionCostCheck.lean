import SigabaNeoStd.Circuit.Polynomial.Degree
import PE.ExpLUT.ReductionAssembleClosed

/-!
# A finite check of the reduction's own code

Each call is checked after substituting its actual size expressions into the machine cost and
the bits of each port. The loop checks keep all round counts independent of the adversary.
The coefficient of an index term is checked using only global sizes, since an outer loop can
charge its head movement before the inner loop's variable has been assigned.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Cost

open SigabaNeo.Circuit.Polynomial

open SigabaNeo (Size)
open SigabaNeo.Circuit

abbrev Classes := String → Option Cls

def global : Classes := fun x ↦
  if x ∈ Body.ownSizeNames then
    if x = "L" ∨ x = "Wq" then some .a else if x = "b" then some .lg else some .k
  else none

def atMost (cls : Classes) (k : ℕ) (e : Size) : Bool :=
  match dg cls e with
  | none => false
  | some j => decide (j ≤ k)

def termOK (t : String × Size) : Bool :=
  !(Body.ownSizeNames.contains t.1) && atMost global 0 t.2

def refOK (r : Ref) : Bool := r.idx.terms.all termOK

def exprOK (cls : Classes) (op : Op) (ps : List Size) (e : Size) : Bool :=
  closedIn op.component.params e && atMost cls 8 (e.subst (substOf (op.component.params.zip ps)))

def portBits (p : Port) : Size := .mul p.count p.width

def callOK (cls : Classes) (op : Op) (ps : List Size) : Bool :=
  ps.length == op.component.params.length && exprOK cls op ps op.impl.cost &&
    (op.component.inputs ++ op.component.outputs).all fun p ↦ exprOK cls op ps (portBits p)

def iterClass (cls : Classes) : Size → Option Cls
  | .var x => if cls x = some .a then none else cls x
  | .pow2 (.var x) => if cls x = some .lg then some .k else none
  | _ => none

def enter (cls : Classes) (i : String) (n : Size) : Classes :=
  fun x ↦ if x = i then iterClass cls n else cls x

mutual
def checkNode (cls : Classes) : Node → Bool
  | .call op ps ins outs => callOK cls op ps && (ins ++ outs).all refOK
  | .seq ns => checkList cls ns
  | .loop i n b => !(Body.ownSizeNames.contains i) && (iterClass cls n).isSome &&
      checkNode (enter cls i n) b
  | .copy d s c => atMost cls 0 c && refOK d && refOK s
  | .select d c a b => [d, c, a, b].all refOK
  | _ => false

def checkList (cls : Classes) : List Node → Bool
  | [] => true
  | n :: ns => checkNode cls n && checkList cls ns
end

def checkAlg (name : String) : Bool :=
  match ownRaw.algorithm? name with
  | some a => checkNode global (ownRaw.body a)
  | none => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem algorithms_checked :
    ["init", "sel", "key", "chal"].all checkAlg = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem buffers_checked : ownRaw.buffers.all (fun b ↦
    atMost global 1 b.length && atMost global 1 b.width) = true := by decide +kernel

end AdvancedCryptography.ExpLUT.Red.Cost
