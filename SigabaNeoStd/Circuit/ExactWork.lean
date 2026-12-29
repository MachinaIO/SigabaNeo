import SigabaNeo.Trusted.Program
import SigabaNeoStd.Circuit.Cost

/-!
# Exact work as a function of the circuit index

Keep calls to the chosen implementation's actual step function and sums with a bound index.
An invariant round becomes a product. Evaluation never runs the circuit or allocates its buffers.
`work_eq` relates the result to the program model, for every circuit and every index.
-/

namespace SigabaNeo.Circuit.ExactWork

/-- A symbolic expression in κ, named sizes and locally bound round indices. -/
inductive Formula where
  | size (e : Size)
  | steps (op : Op) (params : List Size)
  | add (a b : Formula)
  | scale (count : Size) (body : Formula)
  | sum (i : String) (count : Size) (body : Formula)

/-- Track the maximum single call per Component name alongside the sum of all work. The report
merges names with the same definition hash across all algorithms. -/
structure Counts where
  work : ℕ := 0
  peaks : Std.HashMap String ℕ := {}

def Counts.plus (a b : Counts) : Counts :=
  ⟨a.work + b.work, b.peaks.fold (fun m k v => m.insert k (max v (m.getD k 0))) a.peaks⟩

/-- Fold in constant stack space, without materializing the range of round indices. -/
def rounds (n : ℕ) (f : ℕ → Counts) : Counts :=
  n.fold (fun i _ acc => acc.plus (f i)) ({} : Counts)

theorem rounds_work (n : ℕ) (f : ℕ → Counts) :
    (rounds n f).work = ((List.range n).map fun i => (f i).work).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rounds, Nat.fold_succ, Counts.plus, List.range_succ, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton] at ih ⊢
    rw [ih]

namespace Formula

def eval (κ : ℕ) (env : String → ℕ) : Formula → Counts
  | .size e => { work := e.eval κ env }
  | .steps op ps =>
    let w := op.impl.steps (ps.map (·.eval κ env))
    ⟨w, ({} : Std.HashMap String ℕ).insert op.component.name w⟩
  | .add a b => (a.eval κ env).plus (b.eval κ env)
  | .scale n b =>
    let m := n.eval κ env
    if m = 0 then {} else
      let c := b.eval κ env
      { c with work := m * c.work }
  | .sum i n b => rounds (n.eval κ env) fun j => b.eval κ (bindVar env i j)

def mentions (x : String) : Formula → Bool
  | .size e => e.mentions x
  | .steps _ ps => ps.any (·.mentions x)
  | .add a b => a.mentions x || b.mentions x
  | .scale n b => n.mentions x || b.mentions x
  | .sum i n b => n.mentions x || (i != x && b.mentions x)

private theorem size_congr {x : String} (κ : ℕ) {env env' : String → ℕ}
    (agree : ∀ y, y ≠ x → env y = env' y) (e : Size) (h : e.mentions x = false) :
    e.eval κ env = e.eval κ env' := by
  simp [Size.mentions] at h
  induction e with
  | kappa | const => rfl
  | var y =>
    simp [Size.vars] at h
    exact agree y (Ne.symm h)
  | add a b ha hb | mul a b ha hb =>
    simp [Size.vars] at h
    simp only [Size.eval, ha h.1, hb h.2]
  | clog2 a ha | pow2 a ha => simp only [Size.eval, ha h]

theorem eval_congr {x : String} (κ : ℕ) (e : Formula) (h : e.mentions x = false)
    {env env' : String → ℕ} (agree : ∀ y, y ≠ x → env y = env' y) :
    e.eval κ env = e.eval κ env' := by
  induction e generalizing env env' with
  | size s => simp only [eval, size_congr κ agree s h]
  | steps op ps =>
    simp [mentions] at h
    have he : ps.map (·.eval κ env) = ps.map (·.eval κ env') :=
      List.map_congr_left fun s hs => size_congr κ agree s (h s hs)
    simp only [eval, he]
  | add a b ha hb =>
    simp [mentions] at h
    simp only [eval, ha h.1 agree, hb h.2 agree]
  | scale n b hb =>
    simp [mentions] at h
    simp only [eval, size_congr κ agree n h.1, hb h.2 agree]
  | sum i n b hb =>
    simp only [mentions, Bool.or_eq_false_iff] at h
    simp only [eval, size_congr κ agree n h.1]
    congr 1
    funext j
    by_cases hi : i = x
    · subst i
      have he : bindVar env x j = bindVar env' x j := by
        funext y
        by_cases hy : y = x
        · simp [bindVar, hy]
        · simp [bindVar, hy, agree y hy]
      rw [he]
    · exact hb (by simpa [hi] using h.2) fun y hy => by simp [bindVar, agree y hy]

/-- Use multiplication exactly when the bound variable is absent from the round. -/
def loop (i : String) (n : Size) (b : Formula) : Formula :=
  if b.mentions i then .sum i n b else .scale n b

theorem eval_loop (κ : ℕ) (env : String → ℕ) (i : String) (n : Size) (b : Formula) :
    ((loop i n b).eval κ env).work =
      ((List.range (n.eval κ env)).map fun j => (b.eval κ (bindVar env i j)).work).sum := by
  unfold loop
  split
  · exact rounds_work _ _
  · rename_i h
    have he (j : ℕ) : b.eval κ (bindVar env i j) = b.eval κ env :=
      eval_congr κ b (Bool.eq_false_iff.mpr h) fun y hy => by simp [bindVar, hy]
    simp only [eval, he, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
    split
    · rename_i h0
      simp [h0]
    · rfl

end Formula

/-- A term of a specialized work function. The implementation is the one at the call site. -/
structure Term where
  count : ℕ
  op : Op
  params : List ℕ

/-- The part of a point evaluation computable without running any Component step function. -/
structure Deferred where
  glue : ℕ := 0
  terms : List Term := []

def Deferred.value (d : Deferred) : ℕ :=
  d.glue + (d.terms.map fun t => t.count * t.op.impl.steps t.params).sum

/-- Specialize all sizes. Carry the multiplicity through invariant rounds rather than
replicating the terms. Only the index-dependent rounds need to be visited. -/
def Formula.specialize (κ : ℕ) (env : String → ℕ) (w : ℕ) (acc : Deferred) :
    Formula → Deferred
  | .size s => { acc with glue := acc.glue + w * s.eval κ env }
  | .steps op ps => { acc with terms := ⟨w, op, ps.map (·.eval κ env)⟩ :: acc.terms }
  | .add a b => b.specialize κ env w (a.specialize κ env w acc)
  | .scale n b => if n.eval κ env = 0 then acc else b.specialize κ env (w * n.eval κ env) acc
  | .sum i n b => (n.eval κ env).fold (fun j _ d => b.specialize κ (bindVar env i j) w d) acc

theorem Formula.specialize_value (f : Formula) (κ : ℕ) (env : String → ℕ) (w : ℕ) (acc : Deferred) :
    (f.specialize κ env w acc).value = acc.value + w * (f.eval κ env).work := by
  induction f generalizing env w acc with
  | size s | steps =>
    simp only [specialize, Deferred.value, eval, List.map_cons, List.sum_cons]
    omega
  | add a b ha hb =>
    simp only [specialize, hb, ha, eval, Counts.plus, Nat.mul_add, Nat.add_assoc]
  | scale n b hb =>
    simp only [specialize, eval]
    split
    · simp
    · rw [hb, Nat.mul_assoc]
  | sum i n b hb =>
    simp only [specialize, eval, rounds_work]
    generalize n.eval κ env = m
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Nat.fold_succ, hb, ih, List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, Nat.mul_add, Nat.add_assoc]

section
variable (g : Implementation)

mutual
/-- Derive a formula from an expanded body. Resolve sizes in the local environment of each
round, including the stop test of a bounded loop. -/
def ofNode : Node → Formula
  | .call op ps ins outs => .add (.steps op ps)
      (.size (.add (leafGlue (Program.raw g) (.call op ps ins outs)) 1))
  | .seq ns => ofList ns
  | .loop i n b | .parallel i n b =>
      .loop i n (.add (ofNode b) (.size (roundGlue (Program.raw g) i n b)))
  | .until i n s b =>
      .loop i n (.add (ofNode b) (.size (roundGlue (Program.raw g) i n (.seq [b, .copy s s 1]))))
  | n => .size (.add 1 (leafGlue (Program.raw g) n))

def ofList : List Node → Formula
  | [] => .size 0
  | n :: ns => .add (ofNode n) (ofList ns)
end

variable (κ : ℕ)
mutual
theorem ofNode_work : ∀ (n : Node) (env : String → ℕ),
    ((ofNode g n).eval κ env).work = Program.exactWork g κ n env
  | .seq ns, env => by rw [ofNode, Program.exactWork, ofList_work ns]
  | .parallel i n b, env | .loop i n b, env | .until i n _ b, env => by
    simp only [ofNode, Formula.eval_loop, Formula.eval, Counts.plus, ofNode_work b,
      Program.exactWork]
  | .call .., _ => by
    simp only [ofNode, Formula.eval, Counts.plus, Size.eval, Program.exactWork, Nat.add_assoc]
  | .copy .., _ | .select .., _ | .gather .., _ | .oracle .., _ | .invoke .., _ => by
    simp only [ofNode, Formula.eval, Size.eval, Program.exactWork]

theorem ofList_work : ∀ (ns : List Node) (env : String → ℕ),
    ((ofList g ns).eval κ env).work = Program.exactWorkAll g κ ns env
  | [], _ => rfl
  | n :: ns, env => by
    simp only [ofList, Formula.eval, Counts.plus, ofNode_work n, ofList_work ns,
      Program.exactWorkAll]
end
end

def ofAlgorithm (g : Implementation) (a : Algorithm) : Formula := ofNode g (g.body a)

/-- The exact work function of the algorithm in the full-round model. -/
def work (g : Implementation) (a : Algorithm) (κ : ℕ) : ℕ :=
  ((ofAlgorithm g a).eval κ (g.sizeEnv κ)).work

theorem work_eq (g : Implementation) (a : Algorithm) (κ : ℕ) :
    work g a κ = Program.exactWork g κ (g.body a) (g.sizeEnv κ) :=
  ofNode_work g κ _ _

def deferSteps (g : Implementation) (a : Algorithm) (κ : ℕ) : Deferred :=
  (ofAlgorithm g a).specialize κ (g.sizeEnv κ) 1 {}

theorem deferSteps_eq (g : Implementation) (a : Algorithm) (κ : ℕ) :
    (deferSteps g a κ).value = Program.exactWork g κ (g.body a) (g.sizeEnv κ) := by
  rw [← work_eq, deferSteps, Formula.specialize_value]
  simp [work, Deferred.value]

/-- Padded input sizes, including any explicit length fields. -/
def inputSize (g : Implementation) (a : Algorithm) : Size :=
  Size.sum (a.inputs.map fun b => .mul ((Program.raw g).lengthOf b) ((Program.raw g).widthOf b))

theorem inputSize_eq (g : Implementation) (a : Algorithm) (κ : ℕ) :
    (inputSize g a).eval κ (g.sizeEnv κ) = Program.inputBits g κ a.inputs := by
  simp only [inputSize, eval_sum, Program.inputBits, Program.shapes, List.map_map]
  rfl

theorem program_cost {ops : ℕ} (p : Program ops) {a : Algorithm}
    (ha : p.circuit.algorithm? p.alg = some a) :
    p.cost = 1 + Program.descLen p.circuit +
      (Program.inputBits p.circuit p.κ a.inputs + work p.circuit a p.κ) := by
  rw [work_eq, p.cost_eq ha]

end SigabaNeo.Circuit.ExactWork
