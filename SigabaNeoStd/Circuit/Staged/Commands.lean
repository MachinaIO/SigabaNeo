import SigabaNeo.Trusted.Circuit.Controller
import SigabaNeoStd.Circuit.Direct.Compiler.Nodes

/-! A circuit execution with explicit internal component calls. The external
interface and all failures are preserved by the projection. A backend must
implement the component meaning, with the exact supplied input and tape. -/

namespace SigabaNeo.Circuit.Staged
open Cslib
set_option autoImplicit false

abbrev Ports := List (List Nat)
abbrev Library := String → Option (List Nat → Ports → List Bool → Ports)

def Handles (lib : Library) (d : Component) (_arity : Nat) := lib d.name = some d.meaning

structure Job where
  name : String
  args : List Nat
  input : Ports
  coins : List Bool

def Job.result (lib : Library) (j : Job) :=
  ((lib j.name).getD (fun _ _ _ => [])) j.args j.input j.coins

abbrev Response : OracleSpec Job := fun _ => Ports
abbrev Actions (ops : Nat) := Response ⊕ₒ Answer ops
abbrev Commands (ops : Nat) := OracleComp (Actions ops)
abbrev TapeRequest : OracleSpec Nat := fun _ => List Bool
abbrev Packed (ops : Nat) := OracleComp (TapeRequest ⊕ₒ Actions ops)
abbrev Exec (ops : Nat) := OptionT (Packed ops)
abbrev Original (ops : Nat) := OptionT (ProbOracleComp (Program.Spec ops))

variable {ops : Nat} {α β : Type} (lib : Library)

def erase (p : Commands ops α) : ProbOracleComp (Program.Spec ops) α :=
  OracleComp.interpret (OracleComp.sumHandler (spec₁ := Response) (spec₂ := Answer ops)
    (fun j => pure (Job.result lib j)) OracleComp.query) p

/-- Expand each component's tape into exactly the submitted fair draws.
Only the specification needs this expansion. The driver requests the bits
as a block and can use an ordinary executable handler. -/
noncomputable def expandDraws (p : Packed ops α) : Commands ops α :=
  OracleComp.interpret (OracleComp.sumHandler (spec₁ := TapeRequest) (spec₂ := Actions ops)
    (fun n => OracleComp.liftRight (ProbOracleComp.sample (Program.coins n))) OracleComp.query) p

@[simp] theorem expand_bind (p : Packed ops α) (f : α → Packed ops β) :
    expandDraws (p >>= f) = (expandDraws p >>= fun a => expandDraws (f a)) :=
  OracleComp.interpret_bind _ _ _

noncomputable def project (p : Exec ops α) : Original ops α := erase lib (expandDraws p.run)

def external (p : Original ops α) : Exec ops α :=
  OracleComp.liftRight (OracleComp.liftRight p.run)

def draw (n : Nat) : Exec ops (List Bool) :=
  if n = 0 then pure [] else
    OptionT.lift (OracleComp.query (spec := TapeRequest ⊕ₒ Actions ops) (.inl n))

def issue (j : Job) : Exec ops Ports :=
  OptionT.lift (OracleComp.query (spec := TapeRequest ⊕ₒ Actions ops) (.inr (.inl j)))

@[simp] theorem erase_pure (a : α) : erase lib (ops := ops) (pure a) = pure a := rfl

@[simp] theorem erase_bind (p : Commands ops α) (f : α → Commands ops β) :
    erase lib (p >>= f) = (erase lib p >>= fun a => erase lib (f a)) :=
  OracleComp.interpret_bind _ _ _

@[simp] theorem project_external (p : Original ops α) : project lib (external p) = p := by
  apply OptionT.ext
  simp only [project, external, OptionT.run, expandDraws, erase,
    OracleComp.interpret_sumHandler_liftRight, OracleComp.interpret_query_eq_self]

@[simp] theorem project_draw (n : Nat) :
    project lib (ops := ops) (draw n) = Program.handler.coins n := by
  cases n with
  | zero => rfl
  | succ n =>
    apply OptionT.ext
    change erase lib (expandDraws
      (OracleComp.query (spec := TapeRequest ⊕ₒ Actions ops) (.inl (n+1)) >>=
        fun x => pure (some x))) = _
    rw [expand_bind,erase_bind]
    simp only [expandDraws,erase,OracleComp.interpret_query,
      OracleComp.interpret_sumHandler_liftRight,OracleComp.interpret_query_eq_self]
    rfl

@[simp] theorem project_pure (a : α) : project lib (ops := ops) (pure a) = pure a := rfl

@[simp] theorem project_failure : project lib (ops := ops) (failure : Exec ops α) = failure := rfl

@[simp] theorem project_bind (p : Exec ops α) (f : α → Exec ops β) :
    project lib (p >>= f) = (project lib p >>= fun a => project lib (f a)) := by
  apply OptionT.ext
  simp only [project, OptionT.run_bind, Option.elimM, expand_bind, erase_bind]
  simp only [OptionT.run]
  congr 1
  funext a
  cases a <;> rfl

@[simp] theorem project_map (g : α → β) (p : Exec ops α) :
    project lib (g <$> p) = g <$> project lib p := by
  simp only [← bind_pure_comp, project_bind, project_pure]

@[simp] theorem project_issue (j : Job) :
    project lib (ops := ops) (issue j) = pure (Job.result lib j) := rfl

@[simp] theorem project_guard (t : Bool) :
    project lib (ops := ops) (guardM t) = guardM t := by cases t <;> rfl

@[simp] theorem project_mapM (f : α → Exec ops β) (xs : List α) :
    project lib (xs.mapM f) = xs.mapM (fun a => project lib (f a)) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.mapM_cons, project_bind, project_pure, ih]

@[simp] theorem project_foldlM (f : α → β → Exec ops α) (a : α) (xs : List β) :
    project lib (xs.foldlM f a) = xs.foldlM (fun v x => project lib (f v x)) a := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldlM_cons, project_bind, ih]

end SigabaNeo.Circuit.Staged
