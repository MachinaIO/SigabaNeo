import PE.ExpLUT.Practical.IR.RowCode

/-! The cached edge implements the simultaneous update for both public and online rows. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Eval
open ExpLUTIR.Micro

def advance (K : PK p) (C : CT p) (A : FinitePE.Pair p) (s a : ℕ) : FinitePE.Pair p :=
  let B := multiply K C a ((fun r j => rotated s (A.1 r j)),fun j => rotated s (A.2 j))
  (product p ((toPublic K).H (group p s)) B.1, fun j =>
    B.2 j + product p (fun _ l => atD C.2.2.2.1 (base p (group p s) l)) B.1 0 j)

def actions (K : PK p) (C : CT p) (A : FinitePE.Pair p) : Branches (FinitePE.Pair p) :=
  ⟨fun a => multiply K C a A, advance K C⟩

def parent {e : ℕ} {V : Type} (x : Edge e) (A : V) (m : Fin e → V) : V :=
  match x with
  | .read _ => A
  | .child i _ _ => m i

theorem root (h : p.AlgOK) (K : PK p) (C : CT p) (A : FinitePE.Pair p) (a : ℕ) :
    let x := (Edge.read a : Edge 0)
    let b := offline K x A.1
    (b.output,online K C x b A.2) = multiply K C a A := by
  simp only [offline,online,Edge.code,Chain.compute,publish,consume,identity h,finish_eq,finishCT_eq]
  rfl

theorem pair (h : p.AlgOK) (K : PK p) (C : CT p) (A : FinitePE.Pair p)
    {e : ℕ} (x : Edge e) (m : Fin e → FinitePE.Pair p) :
    let b := offline K x (parent x A.1 (fun i => (m i).1))
    (b.output,online K C x b (parent x A.2 (fun i => (m i).2))) = x.eval (actions K C A) m := by
  cases x with
  | read a => exact root h K C A a
  | child i s a =>
    let B : FinitePE.Pair p :=
      ((fun r j => rotated s ((m i).1 r j)),fun j => rotated s ((m i).2 j))
    simp only [parent,offline,online,Edge.code,Chain.compute,publish,consume,
      Edge.eval,actions,finish_eq,advance]
    exact congrArg (fun Y : Under p =>
        (product p ((toPublic K).H (group p s)) (multiply K C a B).1,fun j =>
          Y j + product p (fun _ l => atD C.2.2.2.1 (base p (group p s) l))
            (multiply K C a B).1 0 j)) (finishCT_eq K C a B)
end Eval

end
end AdvancedEncryption.ExpLUT.Practical.IR
