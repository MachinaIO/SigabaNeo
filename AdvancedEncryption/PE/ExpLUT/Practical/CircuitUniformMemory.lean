import PE.ExpLUT.Practical.CircuitUniformInstances

/-! Relocatable kernels for the retry scheduler. All instructions have
three explicit natural addresses and a four-bit Boolean table. Capping
is used only by the lowering to the bounded-address gate library. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Batch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
open ExpLUTSaved.Recipe (Body Table Source Step)
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

abbrev Mem := ℕ → Bool

structure Ref where
  addr : ℕ
  lit : Option Bool := none

structure Bin where
  a : ℕ
  b : ℕ
  fn : Table
  dst : ℕ

variable {m n r z i j : ℕ}
def Ref.read (s : Mem) (x : Ref) : Bool := x.lit.getD (s x.addr)
def Ref.move (z : ℕ) (x : Ref) : Ref := ⟨z+x.addr,x.lit⟩
def Ref.of (x : Source r) : Ref := ⟨x.addr.val,x.literal⟩
def Bin.run (s : Mem) (x : Bin) : Mem := Function.update s x.dst (x.fn.apply (s x.a) (s x.b))
def Bin.move (z : ℕ) (x : Bin) : Bin := ⟨z+x.a,z+x.b,x.fn,z+x.dst⟩
def Bin.of (x : Step r) : Bin :=
  ⟨x.a.addr.val,x.b.addr.val,Recipe.table (fun i j =>
    x.fn.apply (x.a.literal.getD i) (x.b.literal.getD j)),x.dst.val⟩

def exec (xs : List Bin) (s : Mem) : Mem := xs.foldl Bin.run s
def shift (z : ℕ) (s : Mem) : Mem := fun i => s (z+i)

@[simp] theorem exec_nil (s : Mem) : exec [] s = s := rfl
@[simp] theorem exec_cons (x : Bin) (xs : List Bin) (s : Mem) :
    exec (x::xs) s = exec xs (Bin.run s x) := rfl
@[simp] theorem exec_append (xs ys : List Bin) (s : Mem) :
    exec (xs++ys) s = exec ys (exec xs s) := List.foldl_append

@[simp] theorem read_move (z : ℕ) (s : Mem) (x : Ref) :
    Ref.read s (x.move z) = Ref.read (shift z s) x := rfl

theorem run_move (z : ℕ) (s : Mem) (x : Bin) :
    shift z (Bin.run s (x.move z)) = Bin.run (shift z s) x := by
  funext i
  simp [shift,Bin.run,Bin.move,Function.update_apply]

theorem exec_move (z : ℕ) (s : Mem) (xs : List Bin) :
    shift z (exec (xs.map (Bin.move z)) s) = exec xs (shift z s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,exec_cons,ih,run_move,exec_cons]

theorem exec_below (h : i < z) (s : Mem) (xs : List Bin) :
    exec (xs.map (Bin.move z)) s i = s i := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,exec_cons,ih,Bin.run,Function.update_of_ne]
    simp only [Bin.move]; omega

structure Kernel where
  ops : List Bin
  flag : Ref
  out : List Ref

def Kernel.of (b : Body r) : Kernel :=
  ⟨b.steps.map Bin.of,Ref.of b.guard,b.outputs.map Ref.of⟩

def Kernel.move (z : ℕ) (k : Kernel) : Kernel :=
  ⟨k.ops.map (Bin.move z),k.flag.move z,k.out.map (Ref.move z)⟩

def Kernel.run (k : Kernel) (s : Mem) :=
  let t := exec k.ops s
  if Ref.read t k.flag then k.out.map (Ref.read t) else []

theorem kernel_move (z : ℕ) (k : Kernel) (s : Mem) :
    (k.move z).run s = k.run (shift z s) := by
  simp [Kernel.run,Kernel.move,List.map_map,Function.comp_def,exec_move]

def view (s : Store) : Mem := fun i => (s.mem i).getD false

theorem triple_exact (a : List Bool) (x : Step r) (s : Store) :
    let t := (Recipe.triple x).foldl (evalGate a) s
    view t = Bin.run (view s) (Bin.of x) ∧ t.out = s.out := by
  constructor
  · funext i
    by_cases h : i = x.dst.val
    · subst i
      simp [Recipe.triple,Recipe.load,evalGate,update,view,Bin.run,Bin.of,Recipe.Source.read]
    · simp [Recipe.triple,Recipe.load,evalGate,update,view,Bin.run,Bin.of,h,
        show (i : ℤ) ≠ x.dst.val by omega]
  · simp [Recipe.triple,Recipe.load,evalGate,update]

theorem steps_exact (a : List Bool) (xs : List (Step r)) (s : Store) :
    let t := (xs.flatMap Recipe.triple).foldl (evalGate a) s
    view t = exec (xs.map Bin.of) (view s) ∧ t.out = s.out := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    dsimp only
    rw [List.flatMap_cons,List.foldl_append,List.map_cons,exec_cons]
    have e := ih ((Recipe.triple x).foldl (evalGate a) s)
    exact ⟨e.1.trans (congrArg (exec _) (triple_exact a x s).1),e.2.trans (triple_exact a x s).2⟩

theorem write_exact (a : List Bool) (xs : List (Source r)) (s : Store) :
    ((xs.map Recipe.emitIf).foldl (evalGate a) s).out =
      s.out ++ (if s.acc then (xs.map Ref.of).map (Ref.read (view s)) else []) := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.foldl_cons,ih]
    cases h : s.acc <;> simp [evalGate,update,Recipe.emitIf,h,Ref.read,Ref.of,view,Recipe.Source.read]

theorem kernel_exact (a : List Bool) (b : Body r) (s : Store) :
    ((Recipe.emit b).foldl (evalGate a) s).out = s.out ++ (Kernel.of b).run (view s) := by
  let t := (b.steps.flatMap Recipe.triple).foldl (evalGate a) s
  have e : view t = exec (b.steps.map Bin.of) (view s) := (steps_exact a b.steps s).1
  have f : t.out = s.out := (steps_exact a b.steps s).2
  rw [Recipe.emit,List.foldl_append,List.foldl_cons,write_exact]
  unfold Kernel.run Kernel.of
  dsimp only
  rw [←e,←f]
  simp [evalGate,update,Recipe.load,Recipe.Source.read,Ref.read,Ref.of,view,t]
  rfl

end ExpLUTSaved.Uniform.Batch
