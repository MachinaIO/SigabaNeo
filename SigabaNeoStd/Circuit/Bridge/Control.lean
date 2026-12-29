import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
import SigabaNeo.Trusted.Fixed.Machine

/-! A one-work-tape implementation of the NAND program. Two bits of finite
control hold the operands. The program counter advances on every instruction. -/
namespace SigabaNeo.Fixed.Compilation
set_option autoImplicit false
set_option maxHeartbeats 600000

open Turing MultiTapeTM

inductive Instr where
  | pull
  | left
  | right
  | lit (b : Bool)
  | load
  | nand
  | emit
  deriving DecidableEq

abbrev Latches := Bool × Bool
abbrev Script := List Instr

structure Effect where
  latch : Latches
  inputMove : SignType := 0
  write : Option (Option Bool) := none
  workMove : SignType := 0
  output : Option Bool := none

def effect (l : Latches) (arg cell : Option Bool) : Instr → Effect
  | .pull => { latch := l, inputMove := 1, write := some arg, workMove := 1 }
  | .left => { latch := l, workMove := -1 }
  | .right => { latch := l, workMove := 1 }
  | .lit b => { latch := (l.2,b) }
  | .load => { latch := (l.2,cell.getD false) }
  | .nand => { latch := l, write := some (some (!(l.1 && l.2))) }
  | .emit => { latch := l, output := some l.2 }

structure Cpu (bs : List Bool) where
  pos : Fin (bs.length+2) := 1
  mem : ℤ → Option Bool := fun _ => none
  head : ℤ := 0
  latch : Latches := (false,false)
  out : List Bool := []

variable {bs : List Bool} {p : Script}

def tick (c : Cpu bs) (i : Instr) : Cpu bs :=
  let e := effect c.latch (inputAt bs c.pos.val) (c.mem c.head) i
  { pos := moveInputPos c.pos e.inputMove
    mem := match e.write with
      | none => c.mem
      | some b => Function.update c.mem c.head b
    head := c.head + (e.workMove.cast : ℤ)
    latch := e.latch
    out := c.out ++ e.output.toList }

def eval (c : Cpu bs) (p : Script) : Cpu bs := p.foldl tick c

theorem eval_append (c : Cpu bs) (u v : Script) :
    eval c (u++v) = eval (eval c u) v := List.foldl_append

abbrev Control (p : Script) := Fin (p.length+1) × Latches

def cursor (p : Script) (i : Nat) : Fin (p.length+1) :=
  ⟨min i p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩

def transition (p : Script) (q : Control p) (arg : Option Bool) (cell : Fin 1 → Option Bool) :
    Action 1 Bool (Control p) :=
  if h : q.1.val < p.length then
    let e := effect q.2 arg (cell 0) p[q.1.val]
    ⟨e.inputMove,fun _ => (e.write,e.workMove),e.output,some (cursor p (q.1.val+1),e.latch)⟩
  else
    ⟨0,fun _ => (none,0),none,none⟩

def machine (p : Script) : MultiTapeTM 1 Bool (Control p) :=
  ofTr (cursor p 0,false,false) (transition p)

def config (p : Script) (i : Nat) (c : Cpu bs) : Cfg 1 Bool (Control p) bs :=
  ⟨some (cursor p i,c.latch),c.pos,fun _ => c.mem,fun _ => c.head,c.out⟩

theorem one_step (c : Cpu bs) (i : Nat) (h : i < p.length) :
    (machine p).step (config p i c) = config p (i+1) (tick c p[i]) := by
  rw [step_of_state (show (config p i c).state = some (cursor p i,c.latch) from rfl)]
  rw [machine,tr_ofTr,Cfg.inputSymbol_eq_inputAt,transition]
  have hc : (cursor p i).val = i := min_eq_left h.le
  simp only [hc,h,dite_true]
  cases p[i] <;> rfl

theorem run_prefix (p : Script) (bs : List Bool) (u v : Script) (h : p = u ++ v) :
    (machine p).runFrom ((machine p).initCfg bs) u.length =
      config p u.length (eval {} u) := by
  induction u using List.reverseRecOn generalizing v with
  | nil => rfl
  | append_singleton u i ih =>
    have hi : p = u ++ (i::v) := by rw [h,List.append_assoc];rfl
    have hl : u.length < p.length := by rw [hi,List.length_append,List.length_cons];omega
    have he : p[u.length] = i := by
      simp only [hi,List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero]
    rw [List.length_append,List.length_singleton,runFrom_succ,ih _ hi,one_step _ _ hl,he,eval_append]
    rfl

theorem halt (p : Script) (bs : List Bool) :
    let z := (machine p).runFrom ((machine p).initCfg bs) (p.length+1)
    z.Halted ∧ z.output = (eval (bs:=bs) {} p).out := by
  dsimp only
  rw [runFrom_succ,run_prefix _ _ p [] (List.append_nil _).symm]
  let c := eval (bs:=bs) {} p
  rw [step_of_state (show (config p p.length c).state =
      some (cursor p p.length,c.latch) from rfl)]
  simp [machine,transition,cursor,Cfg.Halted,config,c,Action.apply]

theorem machine_correct (p : Script) (bs : List Bool) :
    (machine p).ComputesInTimeAndSpace bs (eval (bs:=bs) {} p).out (p.length+1) (p.length+2) := by
  have h := halt p bs
  refine ⟨⟨p.length+1,h⟩,runsInTime_of_halted h.1,runsInSpace_of_halted h.1 ?_⟩
  exact (MultiTapeNTM.RunPath.space_le_mul_time_add_one
    (.ofDeterministic (machine p) ((machine p).initCfg bs) (p.length+1))).trans_eq (Nat.one_mul _)

end SigabaNeo.Fixed.Compilation
