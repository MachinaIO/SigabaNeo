import VerifiedGate.Trace
import Proofs.Kit.Ordinary

/-! Safety for all admitted executions, including partial histories, and the complete trace. -/
namespace VerifiedGate
open Lachesis Lachesis.Front

set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

abbrev Thread (a : Address) (p : Packet) :=
  Fin (launch a p).nctas × Fin (launch a p).nthreads

def only (a : Address) (p : Packet) : Thread a p :=
  (⟨0,Nat.zero_lt_one⟩,⟨0,Nat.zero_lt_one⟩)

variable {a : Address} {p : Packet}

theorem singleton (u v : Thread a p) : u = v := by
  exact @Subsingleton.elim (Fin 1 × Fin 1) inferInstance u v

def owner (a : Address) (p : Packet) (_ : Thread a p) := region

theorem nodup : (kernel.params.map (·.name)).Nodup := by decide +kernel

theorem vars : kernel.V.vars.filter (·.space != .shared) = kernel.params :=
  layout.vars.trans layout.params.symm

theorem calm : ∀ gi ∈ kernel.body, gi.2.calm = true := by decide +kernel

theorem windows : ∀ gi ∈ kernel.body, Flow.windows gi.2 = true := by decide +kernel

theorem disjoint (t u : Thread a p) (l : Loc) (_ : owner a p t l) (_ : owner a p u l) :
    t = u := singleton _ _

theorem private_output (t : Thread a p) (l : Loc) (hl : owner a p t l) :
    ¬kernel.ParamByte l := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
  rintro ⟨q,_,b,_,h⟩
  contradiction

theorem initialized (t : Thread a p) (l : Loc) (hl : owner a p t l) :
    (launch a p).init kernel l ≠ .leftover := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
  change Val.num 0 ≠ .leftover
  exact nofun

theorem bounded (hp : p.Valid) (t : Thread a p) :
    Flow.BoundedFrom (((launch a p).prog kernel).env t)
      (Flow.Inputs (launch a p) kernel) (Flow.Private kernel (owner a p t)) 14
      (((launch a p).prog kernel).env t).start :=
  (trace a p hp t.1 t.2).bound

/-- Includes prefixes with issued records past a thread's prefix. -/
theorem safe (a : Address) {p : Packet} (hp : p.Valid) :
    ((launch a p).prog kernel).Safe :=
  Flow.private_safe (owner a p) 14 (admits hp a) vars nodup calm windows
    initialized disjoint private_output (bounded hp)

abbrev Executions (a : Address) (p : Packet) (E : Type) :=
  Exec (ids (Thread a p) Nat Nat Loc) E

theorem completed {runs : Thread a p → List (StepOut Loc)} {E : Type}
    {X : Executions a p E} (hp : p.Valid)
    (hc : ((launch a p).prog kernel).Complete runs)
    (hx : ((launch a p).prog kernel).Executes runs X) (ha : X.Admitted)
    (u : Thread a p) :
    (∀ r ∈ runs u, r.Plain) ∧ (runs u).map mark = receipts p := by
  have inputs := (Flow.private_execution (owner a p) 14 (admits hp a) vars nodup calm windows
    disjoint private_output (bounded hp) hc.valid (Prog.runs_later hc.valid)
    (fun _ => List.prefix_refl _) hx ha).1
  obtain ⟨s,hr,he⟩ := hc.run (hc.not_cancels (layout.noCancel (by simp [code]))) u
  exact (trace a p hp u.1 u.2).full hr he (inputs u)

#print axioms safe
#print axioms completed

end VerifiedGate
