import PE.ExpLUT.Practical.IR.ScalarArray

/-! The typed lowering of the shared offline chain. No coefficient, factor or acceptance bit enters the instruction list. -/
namespace ExpLUT.LDL

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

open ExpLUTIR.Micro

/-- Specialize an offline PEIR kernel by its matrix height. The cache
owns both the transformed trap and the factor status. -/
inductive Instruction (rows : Nat) : Port → Port → Type where
  | forward : Instruction rows .trap .spectrum
  | gram : Instruction rows .spectrum .matrix
  | eliminate (p : Elimination rows) : Instruction rows .matrix .factor

def Data : Port → Type
  | .trap => Unit
  | .spectrum => Matrix
  | .matrix => Matrix × Matrix
  | .factor => Matrix × State
  | _ => Empty

variable {m : Nat} {i j : Port}

def Instruction.op : Instruction m i j → Kernel i j
  | .forward => .forwardTrap
  | .gram => .gram
  | .eliminate _ => .eliminate

def forget : {i j : Port} → Chain (Instruction m) i j → Chain Kernel i j
  | _,_,.stop => .stop
  | _,_,.step cmd next => .step cmd.op (forget next)

def offline (m : Nat) : Chain (Instruction m) .trap .factor :=
  .step .forward (.step .gram (.step (.eliminate (ExpLUTIR.Micro.factor m)) .stop))

theorem offline_lowering (m : Nat) : forget (offline m) = prepare := rfl

def issue (s : Slot) (init : Matrix) :
    {i j : Port} → Instruction s.rows i j → Data i → Program (Data j)
  | _,_,.forward,() => s.forward
  | _,_,.gram,t => seq (s.matrix t init) fun g => .ret (t,g)
  | _,_,.eliminate p,v => seq (compile p v.2) fun r => .ret (v.1,r)

def emit (s : Slot) (init : Matrix) :
    {i j : Port} → Chain (Instruction s.rows) i j → Data i → Program (Data j)
  | _,_,.stop,x => .ret x
  | _,_,.step cmd next,x => seq (issue s init cmd x) (emit s init next)

def Slot.program (s : Slot) (init : Matrix) : Program (Matrix × State) :=
  emit s init (offline s.rows) ()

theorem Slot.result (s : Slot) (init : Matrix) :
    value (s.program init) =
      let t := value s.forward
      (t,factorSpec s.rows (value (s.matrix t init))) := by
  simp only [program,offline,emit,issue,Data,value_seq,compile_value,value]

/-- One client observes the status exactly once, after all scalar
operations. Unsuccessful outputs cannot be consumed downstream. -/
def Slot.publish (s : Slot) (init : Matrix) : Option (Matrix × Matrix) :=
  let (t,g) := value (s.program init)
  if g.ok then some (t,g.matrix) else none

theorem Slot.publish_iff (s : Slot) (init t a : Matrix) :
    s.publish init = some (t,a) ↔
      value s.forward = t ∧ factorSpec s.rows (value (s.matrix t init)) = ⟨a,true⟩ := by
  rw [publish,result]
  dsimp only
  generalize value s.forward = v
  by_cases eq : v = t
  · subst v
    cases factorSpec s.rows (value (s.matrix t init)) with
    | mk g ok => cases ok <;> simp
  · split <;> simp [eq]

end ExpLUT.LDL
