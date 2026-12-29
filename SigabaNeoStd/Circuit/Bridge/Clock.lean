import SigabaNeoStd.Circuit.Bridge.Script

/-! Exact clock, including all head motion and the final halt. Counting uses
addresses and lengths directly and does not allocate the movement instructions. -/
namespace SigabaNeo.Fixed.Compilation
open SigabaNeo.Circuit.Direct
set_option autoImplicit false
set_option maxHeartbeats 600000

open Simulation Turing MultiTapeTM

variable {Γ Δ : List Ty} {s m : Nat} {bs : List Bool}

def readTime : Pin → Nat
  | .lit _ => 1
  | .input i => 2*i+1

def gateTime : Nat → Code → Nat
  | _,[] => 0
  | s,g::gs => (readTime g.1 + readTime g.2 + (2*s+1)) + gateTime (s+1) gs

def emitTime : List Pin → Nat
  | [] => 0
  | a::as => (readTime a+1) + emitTime as

def Program.time (p : Program) := 2*p.input + gateTime p.input p.gates + emitTime p.ports + 1

theorem visit_length (i : Nat) (a : Instr) : (visit i a).length = 2*i+1 := by
  simp [visit]
  omega

theorem read_length (a : Pin) : (readPin a).length = readTime a := by
  cases a with
  | input => exact visit_length _ _
  | lit => rfl

theorem gate_length (s : Nat) (gs : Code) : (assemble s gs).length = gateTime s gs := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih => simp only [assemble,writeGate,List.length_append,read_length,visit_length,ih,gateTime]

theorem emit_length (as : List Pin) : (emit as).length = emitTime as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [emit,List.length_append,read_length,List.length_singleton,ih,emitTime]

theorem Program.time_eq (p : Program) : p.time = p.script.length + 1 := by
  simp only [time,script,fetch,List.length_append,List.length_replicate,gate_length,emit_length,two_mul]

theorem Program.halts_iff (p : Program) (bs : List Bool) (t : Nat) :
    let tm := machine p.script
    (tm.runFrom (tm.initCfg bs) t).Halted ↔ p.time ≤ t := by
  dsimp only
  rw [p.time_eq]
  constructor
  · intro h
    by_contra! hn
    have ht : t ≤ p.script.length := Nat.le_of_lt_succ hn
    have he := run_prefix p.script bs (p.script.take t) (p.script.drop t) (List.take_append_drop _ _).symm
    rw [List.length_take,min_eq_left ht] at he
    rw [he] at h
    simp [Cfg.Halted,config] at h
  · intro ht
    have h := (halt p.script bs).1
    rw [runFrom_eq_of_halt _ _ ht h]
    exact h

theorem read_bound {a : Pin} (ha : Ready s a) : readTime a ≤ 2*s+1 := by
  cases a with
  | input i =>
    change i<s at ha
    rw [readTime]
    omega
  | lit => exact Nat.le_add_left _ _

theorem gate_bound {gs : Code} (h : Ordered s gs) (hm : s+gs.length ≤ m) :
    gateTime s gs ≤ gs.length * (6*m+3) := by
  induction gs generalizing s with
  | nil => simp [gateTime]
  | cons g gs ih =>
    rcases g with ⟨p,q⟩
    rw [List.length_cons] at hm
    have hu := read_bound h.1
    have hv := read_bound h.2.1
    have hw := ih h.2.2 (by omega)
    rw [gateTime,List.length_cons,Nat.succ_mul gs.length]
    dsimp only
    omega

theorem emit_bound {as : List Pin} (h : ∀ a ∈ as, Ready s a) :
    emitTime as ≤ as.length * (2*s+2) := by
  induction as with
  | nil => simp [emitTime]
  | cons a as ih =>
    have hu := read_bound (h a List.mem_cons_self)
    have hv := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    rw [emitTime,List.length_cons,Nat.succ_mul]
    omega

/-- A quadratic bound in the interface sizes and number of NAND gates. -/
def bound (n g o : Nat) :=
  let m := n+g
  2*n + g*(6*m+3) + o*(2*m+2) + 1

theorem Valid.time_le {g : Circuit Γ Δ} {p : Program} (v : Valid p g) :
    p.time ≤ bound (total Γ+g.coins) g.work (total Δ) := by
  rw [← v.inputs,← v.gates,← v.ports]
  dsimp only [Program.time,bound]
  have hu := gate_bound v.ordered le_rfl
  have hv := emit_bound v.ready
  omega

end SigabaNeo.Fixed.Compilation
