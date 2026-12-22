import VerifiedGate.Syntax

/-! Check the stateful decoder one declaration or instruction at a time. Each state describes the entire live frame, register allocation, literal history and emitted code. -/
namespace VerifiedGate
open Lachesis Lachesis.Front

set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

namespace Reader

abbrev Scope := Lachesis.Front.Frame
abbrev Context := List Scope × List Nat × Nat × Nat × List String × Array Nat ×
  Array (Stm × Option (List Nat)) × List (String × Nat × Nat) ×
  List (String × List Nat × List String) × List (String × Nat) × List (String × List String)
abbrev Action := BItem → Context → DM (ForInStep Context)

def items : List BItem :=
  tree.flatMap fun
  | .entry _ _ _ body => body
  | _ => []

def globals : Scope := params.map fun v => (v.name,.var v)
def initial : List Scope := [[],globals,[]]

noncomputable def subroutine :=
  Fast.Impl.Lachesis.Front.readBody { name := fun _ => none } kernel.V initial
    0 [] items 1 {} 0 0

open Lean Meta Elab Term in
elab "loopPart%" part:num : term => do
  let body ← withTransparency .all <| withCanUnfoldPred
    (fun _ c => pure (c.name != ``Bind.bind)) (whnf (mkConst ``subroutine))
  unless body.isAppOf ``Bind.bind do throwError "unrecognized reader"
  let loop := body.getAppArgs[body.getAppNumArgs-2]!
  unless loop.isAppOf ``ForIn.forIn do throwError "unrecognized loop"
  if part.getNat = 0 then return loop.getAppArgs.back!
  return body.getAppArgs.back!

/-- This is the actual loop action of the front end. The final congruence
checks that the extracted term is the action occurring in the source reader. -/
noncomputable def action : Action := loopPart% 0
abbrev Result := Body × List Nat × Nat × Nat × List String × Scope
noncomputable def finish : Context → DM Result := loopPart% 1

def scan (act : Action) (xs : List BItem) (s : Context) (d : DState) :=
  (ForIn.forIn xs s act).run d

theorem scan_step (act : Action) (x : BItem) (xs : List BItem)
    (s s' : Context) (d d' : DState)
    (h : (act x s).run d = .ok (.yield s',d')) :
    scan act (x::xs) s d = scan act xs s' d' := by
  rw [scan,List.forIn_cons, StateT.run_bind,h]
  rfl

def declared : Scope :=
  [("%d<0>",.reg 7 (.b 64)),("%d<1>",.reg 8 (.b 64)),("%d<2>",.reg 9 (.b 64)),
   ("%d<3>",.reg 10 (.b 64)),("%d<4>",.reg 11 (.b 64)),("%d<5>",.reg 12 (.b 64)),
   ("%r<0>",.reg 1 (.b 32)),("%r<1>",.reg 2 (.b 32)),("%r<2>",.reg 3 (.b 32)),
   ("%r<3>",.reg 4 (.b 32)),("%r<4>",.reg 5 (.b 32)),("%r<5>",.reg 6 (.b 32)),
   ("%p",.reg 0 .pred)]

def statements : List Stm :=
  (code.take 13).map (fun x => (x.1,Out.ins [x.2])) ++ [(none,.ret)]

def literalCount (n : Nat) : Nat :=
  [0,1,2,3,4,5,6,7,7,8,9,9,10,11,11].getD n 11

def literals := [0,0,0,0,0,0,0,3,6,63,0]

def count (j : Nat) := [0,1,7].getD j 13

def cursor (j : Nat) : Context :=
  let k := count j
  let n := j-3
  ([declared.drop (13-k), globals, []],[0],1,k,[],
    (literals.take (literalCount n)).toArray,
    ((statements.take n).map fun x => (x,some [0])).toArray,[],[],[],[])

def decoder (j : Nat) : DState :=
  { regs := ([7,1,2,3,8,9,0,10,4,5,11,12].take (j-3)).map some }

def atLine (j : Nat) := items.getD j .close

def Reached (j : Nat) : Prop :=
  (action (atLine j) (cursor j)).run (decoder j) =
    .ok (.yield (cursor (j+1)),decoder (j+1))

theorem opened : subroutine = (ForIn.forIn items (cursor 0) action >>= finish) := by rfl'

def finalBody : Body := ⟨statements.toArray,[],[]⟩
def finalValue : Result := (finalBody,literals,13,1,[],declared)

private theorem line (j : Nat) (h : Reached j) (rest : List BItem) :
    scan action (atLine j :: rest) (cursor j) (decoder j) =
      scan action rest (cursor (j+1)) (decoder (j+1)) :=
  scan_step _ _ _ _ _ _ _ h

theorem line0 : Reached 0 := by unfold Reached; rfl'

theorem line1 : Reached 1 := by unfold Reached; rfl'

theorem line2 : Reached 2 := by unfold Reached; rfl'

theorem line3 : Reached 3 := by unfold Reached; rfl'

theorem line4 : Reached 4 := by unfold Reached; rfl'

theorem line5 : Reached 5 := by unfold Reached; rfl'

theorem line6 : Reached 6 := by unfold Reached; rfl'

theorem line7 : Reached 7 := by unfold Reached; rfl'

theorem line8 : Reached 8 := by unfold Reached; rfl'

theorem line9 : Reached 9 := by unfold Reached; rfl'

theorem line10 : Reached 10 := by unfold Reached; rfl'

theorem line11 : Reached 11 := by unfold Reached; rfl'

theorem line12 : Reached 12 := by unfold Reached; rfl'

theorem line13 : Reached 13 := by unfold Reached; rfl'

theorem line14 : Reached 14 := by unfold Reached; rfl'

theorem line15 : Reached 15 := by unfold Reached; rfl'

theorem line16 : Reached 16 := by unfold Reached; rfl'

theorem scanned : scan action items (cursor 0) (decoder 0) =
    .ok (cursor 17,decoder 17) := by
  rw [show items = [atLine 0,atLine 1,atLine 2,atLine 3,atLine 4,
    atLine 5,atLine 6,atLine 7,atLine 8,atLine 9,
    atLine 10,atLine 11,atLine 12,atLine 13,atLine 14,
    atLine 15,atLine 16] by rfl']
  rw [line 0 line0,line 1 line1,line 2 line2,line 3 line3,
    line 4 line4,line 5 line5,line 6 line6,line 7 line7,
    line 8 line8,line 9 line9,line 10 line10,line 11 line11,
    line 12 line12,line 13 line13,line 14 line14,line 15 line15,
    line 16 line16]
  rfl

theorem body : subroutine.run {} = .ok (finalValue,decoder 17) := by
  have h := scanned
  unfold scan at h
  change subroutine.run (decoder 0) = _
  rw [opened, StateT.run_bind, h]
  rfl'

theorem code_ok : codeOf [finalBody] = .ok (code,[0]) := by rfl'

#print axioms scanned
#print axioms body
#print axioms code_ok
end Reader

end VerifiedGate
