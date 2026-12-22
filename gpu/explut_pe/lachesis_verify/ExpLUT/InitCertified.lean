import ExpLUT.InitSchedule
import ExpLUT.InitSound

/-! The static write certificate is exact even when predication changes
the number of issued instructions. The list in the theorem is in temporal
order and includes repeated writes. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify


def unvalue (log : List (Bank × Nat × Nat)) : List Address :=
  log.map (fun (b,u,_) => (b,u))

theorem record_exec (x : Data) (p : Args) (a : Act) :
    unvalue (x.exec p a).log = record a (unvalue x.log) := by
  cases a <;> simp [Data.exec,record,Data.putReg,Data.save,Data.read,Data.write,unvalue]
  all_goals repeat' first | contradiction | split | rfl

theorem certify_ok {c : Context} {cs : Body} {n k budget : Nat} {s : State}
    {writes : List Address} {p : Args} {x : Data}
    (ok : certify c cs n s k (unvalue x.log) = .pass budget writes) :
    inspect c cs n s k = .pass budget ∧ unvalue (circuit c cs p n s x).log = writes := by
  induction n generalizing s k x with
  | zero => simp [certify] at ok
  | succ n ih =>
    rw [certify] at ok
    rw [inspect,circuit]
    split at ok
    next eq => cases ok; rw [eq];exact ⟨rfl,rfl⟩
    next line ne eq =>
      split at ok
      next z st =>
        rw [← record_exec _ p] at ok
        have h := ih ok
        rw [eq]
        constructor
        · split
          · grind
          · rename_i he; cases he;rw [st];exact h.1
          contradiction
        · split
          · grind
          · rename_i he; cases he;rw [st];exact h.2
          · rename_i none; exact False.elim (none _ rfl)
      contradiction
    contradiction

def program (a : Mode) (p : Args) (steps : Nat) (body : Code) (w : Words) (i : Nat) :=
  compute (context a p steps i) body.toArray p w (ceiling a)

theorem bounds (a : Mode) : 26 ≤ ceiling a ∧ ceiling a ≤ 12000000 := by
  rcases a with ⟨t,b⟩
  cases t <;> cases b <;> decide

theorem active_certified {l : Lane} {m : Bytes} {steps fuel : Nat} {ws : Words}
    (hs : steps = 1 ∨ steps = 2) (hi : l.i < l.a.n)
    (front : l.a.Matches l.body l.a.stop) (code : validCode l.a l.body.toArray)
    (cost : ceiling l.a ≤ fuel) (fresh : Fresh m)
    (region : Region l (context l.a l.p steps l.i))
    (value : Valued (context l.a l.p steps l.i) l.p ws)
    (resident : Resident l (context l.a l.p steps l.i) m ws) :
    let y := program l.a l.p steps l.body ws l.i
    let c := context l.a l.p steps l.i
    ∃ g u, run (l.w m) fuel {pc := (l.w m).e.entry} = some ⟨g,u⟩ ∧ g.pc = l.body.length ∧
      Effect l c m u y ∧ unvalue y.log = (plan c).reverse := by
  let c := context l.a l.p steps l.i
  obtain ⟨budget,ok,paid⟩ := valid_for (p := l.p) code hi hs
  obtain ⟨pass,logs⟩ := certify_ok (p := l.p) (x := seed l.a l.p l.i ws)
    (c := c) (s := start c) (k := 0) (n := ceiling l.a) (cs := l.body.toArray)
    (budget := budget) (writes := (plan c).reverse) ok
  obtain ⟨g,u,exec,pc,eff⟩ := active_sound front hi region fresh value resident pass
    (paid.trans cost) ((bounds l.a).1.trans cost)
  exact ⟨g,u,exec,pc,eff,logs⟩

end Verify
end ExpLUT.InitPTX
