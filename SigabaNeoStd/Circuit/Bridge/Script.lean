import SigabaNeoStd.Circuit.Bridge.Tape
import SigabaNeoStd.Circuit.Bridge.Program

/-! Assemble the gate stream and the final output wiring. Each pin read returns
to cell zero. NAND writes are made at consecutive fresh addresses. -/
namespace SigabaNeo.Fixed.Compilation
open SigabaNeo.Circuit.Direct
set_option autoImplicit false
set_option maxHeartbeats 600000


variable {bs : List Bool} {c : Cpu bs}

def readPin : Pin → Script
  | .input i => visit i .load
  | .lit b => [.lit b]

theorem read_correct (h : c.head=0) (a : Pin) :
    eval c (readPin a) = {c with latch := (c.latch.2,a.read (memory c))} := by
  cases a with
  | input i => exact visit_load c h i
  | lit b => simp [eval,readPin,tick,effect,Pin.read]

def writeGate (s : Nat) (g : Step) : Script :=
  readPin g.1 ++ readPin g.2 ++ visit s .nand

theorem write_gate (h : c.head=0) (s : Nat) (g : Step) :
    eval c (writeGate s g) =
      {c with
        latch := (g.1.read (memory c),g.2.read (memory c))
        mem := Function.update c.mem s (some (value (memory c) g))} := by
  rw [writeGate,eval_append,eval_append,read_correct h,
      read_correct (c:={c with latch := (c.latch.2,g.1.read (memory c))}) h]
  rw [visit_nand _ (by exact h)]
  rfl

theorem memory_write (h : c.head=0) (s : Nat) (g : Step) :
    memory (eval c (writeGate s g)) = Function.update (memory c) s (value (memory c) g) := by
  rw [write_gate h]
  funext i
  by_cases hi : i=s
  · subst i
    simp [memory]
  · simp [memory,Function.update_of_ne hi,Function.update_of_ne (by exact_mod_cast hi : (i : ℤ) ≠ s)]

def assemble : Nat → Code → Script
  | _,[] => []
  | s,g::gs => writeGate s g ++ assemble (s+1) gs

theorem assemble_correct (h : c.head=0) (s : Nat) (gs : Code) :
    let d := eval c (assemble s gs)
    d.head=0 ∧ d.out=c.out ∧ memory d=execute s (memory c) gs := by
  induction gs generalizing s c with
  | nil => exact ⟨h,rfl,rfl⟩
  | cons g gs ih =>
    rw [assemble,eval_append]
    have hh : (eval c (writeGate s g)).head=0 := by rw [write_gate h];exact h
    obtain ⟨ha,hb,hc⟩ := ih hh (s+1)
    rw [memory_write h] at hc
    exact ⟨ha,hb.trans (by rw [write_gate h]),hc⟩

def emit : List Pin → Script
  | [] => []
  | a::as => readPin a ++ [.emit] ++ emit as

theorem read_emit (h : c.head=0) (a : Pin) :
    eval c (readPin a ++ [.emit]) =
      {c with latch := (c.latch.2,a.read (memory c)),out := c.out ++ [a.read (memory c)]} := by
  rw [eval_append,read_correct h]
  simp [eval,tick,effect]

theorem emit_correct (h : c.head=0) (as : List Pin) :
    (eval c (emit as)).out = c.out ++ as.map (Pin.read (memory c)) := by
  induction as generalizing c with
  | nil => simp [emit,eval]
  | cons a as ih =>
    rw [emit,eval_append,read_emit h,ih (by exact h)]
    simp only [List.append_assoc,List.singleton_append,List.map_cons]
    rfl

def Program.script (p : Program) : Script :=
  fetch p.input ++ assemble p.input p.gates ++ emit p.ports

theorem Program.script_correct (p : Program) (bs : List Bool) (h : p.input=bs.length) :
    (Compilation.eval (bs:=bs) {} p.script).out = p.eval bs := by
  rw [script,eval_append,eval_append,h]
  obtain ⟨ha,hb,hc⟩ := fetch_correct bs
  obtain ⟨hd,he,hf⟩ := assemble_correct ha bs.length p.gates
  rw [emit_correct hd,he,hb,List.nil_append,hf,hc,Program.eval,h]

end SigabaNeo.Fixed.Compilation
