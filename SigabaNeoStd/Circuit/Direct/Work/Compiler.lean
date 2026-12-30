import SigabaNeoStd.Circuit.Direct.Compiler.Until
import SigabaNeoStd.Circuit.Direct.Work

/-!
# Evaluating a compiled schedule without constructing its routes

Only public size parameters influence the NAND count. These equations expose
the installed kernels and preserve every iteration, including rounds after an
early stop. They also apply when the compiler used schedule sharing.
-/

namespace SigabaNeo.Circuit.Direct.Compiler
open ExactWork (rounds rounds_work)

theorem rounds_const (n c : ℕ) : rounds n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [rounds]
  | succ n ih => rw [rounds, Nat.fold_succ, ← rounds, ih, Nat.succ_mul]

theorem rounds_geometric (n c : ℕ) : rounds n (fun i => 2^i * c) = (2^n - 1) * c := by
  induction n with
  | zero => simp [rounds]
  | succ n ih =>
    rw [rounds, Nat.fold_succ, ← rounds, ih, ← Nat.add_mul, pow_succ]
    congr 1
    have : 0 < 2^n := by positivity
    omega

theorem Template.rounds_work (n : ℕ) (i : String) (a : Template) (e : WiringEnv) :
    (Template.rounds n i a e).work =
      ExactWork.rounds n (fun j => (a.make (bindVar e i j)).work) := by
  rw [Plan.work_exact, Template.rounds_phases, ExactWork.rounds_work]
  generalize List.range n = js
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ih, ← Plan.work_exact]

def callWork (lib : Library) (name : String) (args : List ℕ) : ℕ :=
  ((lib name args).map Kernel.work).getD 0

variable (g : Implementation) (k : ℕ) (lib : Library)

mutual
def nodeWork : Node → WiringEnv → ℕ
  | .call op ps .., e => callWork lib op.component.name (ps.map (·.eval k e))
  | .select d c .., e => (probe ((width g c).eval k e)).work + (Block.mux ((width g d).eval k e)).work
  | .gather d b idx, e => (Template.gather g k d b idx |>.make e).work
  | .seq ns, e => nodesWork ns e
  | .loop i n b, e | .parallel i n b, e =>
    rounds (n.eval k e) fun j => nodeWork b (bindVar e i j)
  | .until i n stop b, e =>
    rounds (n.eval k e) fun j =>
      let f := bindVar e i j
      nodeWork b f + (advance g k stop (writes b) f).work
  | .copy .., _ | .oracle .., _ | .invoke .., _ => 0

def nodesWork : List Node → WiringEnv → ℕ
  | [], _ => 0
  | n :: ns, e => nodeWork n e + nodesWork ns e
end

mutual
theorem emit_work : ∀ (n : Node) (e : WiringEnv),
    ((emit g k lib n).make e).work = nodeWork g k lib n e
  | .call op ps ins outs, e => by
    simp only [emit, Template.call, nodeWork, callWork]
    cases lib op.component.name (ps.map (·.eval k e)) with
    | none => rfl
    | some kernel => rcases kernel with ⟨_, _ | _⟩ <;> rfl
  | .seq ns, e => by rw [emit, nodeWork, emitAll_work ns e]
  | .loop i n b, e | .parallel i n b, e => by
    simp only [emit, Template.loop, Template.rounds_work, nodeWork, emit_work b]
  | .until i n stop b, e => by
    simp only [until_work, nodeWork, rounds_work, emit_work b]
  | .copy .., _ | .select .., _ | .gather .., _ | .oracle .., _ | .invoke .., _ => rfl

theorem emitAll_work : ∀ (ns : List Node) (e : WiringEnv),
    ((emitAll g k lib ns).make e).work = nodesWork g k lib ns e
  | [], _ => rfl
  | n :: ns, e => by
    simp only [emitAll, Template.seq, Plan.seq_work, nodesWork, emit_work n, emitAll_work ns]
end

theorem standard_work (name : String) {a : Algorithm} (ha : g.algorithm? name = some a) :
    (standard g k name).work = nodeWork g k library (g.body a) (g.sizeEnv k) := by
  simp only [standard, compileWith, ha, emit_work]

end SigabaNeo.Circuit.Direct.Compiler
