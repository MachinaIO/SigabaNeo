import ExpLUT.InitTemplates
import ExpLUT.InitSetupEnd
import ExpLUT.InitCompEnd
import ExpLUT.InitKeyEnd
import ExpLUT.InitBottom

/-! Executable structural check, independent of all launch data and replay.
It includes the complete ABI, decoded warnings and all global store PCs. -/
open Lachesis Lachesis.Front ExpLUT ExpLUT.InitPTX
namespace Lachesis
deriving instance DecidableEq for Instr
namespace Front
deriving instance DecidableEq for Var, Vars, Warned, KDecoded
end Front
end Lachesis
namespace ExpLUT.InitPTX

def globalPCs (cs : Code) : List Nat :=
  (cs.zipIdx.filterMap fun (line,i) => match line.2 with
    | .st _ (.sp .global) .. => some i
    | _ => none)

def fields : List Field := [.message,.half,.helper,.bottom]
def Mode.writes (a : Mode) : List Nat :=
  let count := if a.task = .key then 16*a.L else 32*a.L
  List.range' (a.cut+a.lastStores.length-count) count ++
  if a.task = .enc then fields.flatMap fun f => List.range' (f.pc a.wide) count else []

def audit (a : Mode) (d : KDecoded) : Bool :=
  let b := d.body
  decide (d = a.kernel b) &&
    decide (b.take (a.head a.stop).length = a.head a.stop) &&
    decide (b[a.stop]? = some (none,.exit)) &&
    decide ((b.drop a.cut).take a.lastStores.length = a.lastStores) &&
    (if a.task = .enc then fields.all fun f =>
       decide ((b.drop (f.pc a.wide)).take (f.code a.wide).length = f.code a.wide)
     else decide (b.drop (a.cut+a.lastStores.length) = [(none,.exit),(none,.exit)])) &&
    decide (globalPCs b = a.writes)

theorem audit_ok {a : Mode} {d : KDecoded} (ok : audit a d) :
    d = a.kernel d.body ∧ Template a d.body ∧ globalPCs d.body = a.writes := by
  simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨ker,head⟩,exit⟩,last⟩,other⟩,all⟩ := ok
  refine ⟨ker,⟨⟨head,exit⟩,last,?_,?_⟩,all⟩
  · intro ne
    rw [ite_eq_right ne] at other
    exact of_decide_eq_true other
  · intro enc f
    unfold Segment
    rw [ite_eq_left enc] at other
    exact of_decide_eq_true (List.all_eq_true.mp other f (by cases f <;> simp [fields]))

def cuts (a : Mode) : List (Nat × Code) :=
  let b := a.wide
  match a.task with
  | .setup => [(a.prologue.length+1,Setup.test b),(Setup.left b,Setup.fetch b),
      (Setup.endPC b,Setup.reload b)]
  | .companion => [(25,Companion.entryCode b),(Companion.splitPC b,Companion.bottomCode b),
      (Companion.startPC b,Companion.endCode b)]
  | .key => [(Key.startPC b,Key.copy b)]
  | .enc => []

def slices (a : Mode) (body : Code) : Bool :=
  (cuts a).all fun (j,cs) => decide ((body.drop j).take cs.length = cs)

theorem slices_ok {a : Mode} {body : Code} (ok : slices a body) {pc : Nat} {cs : Code}
    (item : (pc,cs) ∈ cuts a) : Segment body pc cs :=
  by unfold Segment; exact of_decide_eq_true (List.all_eq_true.mp ok _ item)

end ExpLUT.InitPTX
