import SigabaNeo.Trusted.Circuit
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Circuit programs

The model of computation of Sigaba Neo, shared by the algorithms of primitives
(`SigabaNeo.Trusted.Primitive`), by attackers (`SigabaNeo.Trusted.Assumption`) and by reductions:
everything runs as an implementation circuit (`docs/CIRCUIT.md`). There is no other machine model.

`Program ops` is one algorithm of an implementation circuit at one index `κ`, with `ops` oracle
channels: an `oracle` node named `"i"` queries channel `i`. A family of programs, one at each
index, is non-uniform: an attacker may choose a different circuit at every index.

**Words.** A program, like an oracle node, exchanges words (bit strings) through *word ports*: a
port is one buffer region of `n` elements of `w` bits, optionally followed by a one-element region
holding the length of the word in bits. A word is written into a port big-endian, `w` bits per
element, padded with zeros and cut at `n w` bits; the length region then holds the number of bits
kept, modulo `2 ^ w'` for its width `w'` (its other elements are zero). A port is read as the bits of its elements, cut at the length if the port has one. The
algorithm run by a program has its input word port as its input buffers and its output word port
as its output buffers.

* `Program.runOracle`: the run as an interactive program: fair coins for the randomized Components and one
  query per oracle node. A run that fails (a wrong algorithm name or a violated precondition)
  outputs the empty word.
* `Program.runWith`, `Program.run`: the joint law of the output and an oracle state, and the
  output law without oracles.
* `Program.cost`: the exact cost at `κ`: the exact number of steps of every implementation call
  (`Impl.steps`, proved), input preparation, the glue of the circuit (`SigabaNeo.Trusted.Circuit.Cost`), every
  loop at its full count, plus the description length of the circuit and of the machine of every call
  (`Impl.size`). Counting descriptions excludes the attackers with a hard-wired table that exist
  non-constructively at fixed parameters (Bernstein–Lange, De–Trevisan–Tulsiani).
* `Program.costWith c`: the cost plus the charges of the queries (`Program.queryCost`): each
  oracle node pays the largest charge `c` of a query of at most its number of bits.
* `Program.Deterministic`: the algorithm calls no randomized Component.
* `Program.acceptProb`, `Program.solveProb`: success probabilities on a decision and a search
  problem.
-/

namespace SigabaNeo

open Cslib Circuit

/-- One algorithm of an implementation circuit at one index, with `ops` oracle channels. -/
structure Program (ops : ℕ := 0) where
  circuit : Implementation
  /-- The algorithm run. -/
  alg : String
  /-- The index at which the sizes of the circuit are evaluated. -/
  κ : ℕ

namespace Program

/-! ### Words and ports -/

/-- A number from its bits, most significant first. -/
def ofBitsBE (bs : List Bool) : ℕ := bs.foldl (fun acc b => 2 * acc + b.toNat) 0

/-- A word in a word port of the given shapes (number of elements and width of each region). Every
region gets exactly its number of elements, each fitting its width: the first holds the word, each
other one the number of bits kept (reduced modulo `2 ^ w'`), then zeros. -/
def wordIn (shapes : List (ℕ × ℕ)) (x : List Bool) : List (List ℕ) :=
  match shapes with
  | [] => []
  | (n, w) :: rest =>
    let elems := (List.range n).map fun k =>
      let c := (x.drop (k * w)).take w
      ofBitsBE (c ++ List.replicate (w - c.length) false)
    elems :: rest.map fun (m, w') =>
      (List.range m).map fun k => if k = 0 then min x.length (n * w) % 2 ^ w' else 0

/-- The word in a word port: the bits of its elements, cut at the length if it has one. -/
def wordOf (vals : List (List ℕ × ℕ)) : List Bool :=
  match vals with
  | [] => []
  | (xs, w) :: rest =>
    let bits := xs.flatMap (Component.bitsBE w)
    match rest with
    | (l :: _, _) :: _ => bits.take l
    | _ => bits

/-! ### Runs -/

variable {ops : ℕ}

/-- The queries of a program: a channel and a word, answered with a word. -/
abbrev Spec (ops : ℕ) := fun _ : Fin ops × List Bool => List Bool

/-- `n` fair coins. -/
noncomputable def coins (n : ℕ) : ProbComp (List Bool) :=
  (List.replicate n ()).mapM fun _ => ProbComp.uniform Bool

/-- Coins are fair; the oracle node `"i"` queries channel `i`. -/
noncomputable def handler : Handler (OptionT (ProbOracleComp (Spec ops))) where
  coins n := OptionT.lift (ProbOracleComp.sample (coins n))
  oracle o ins outs := do
    let some i := o.toNat? | failure
    if h : i < ops then
      let a ← OptionT.lift (ProbOracleComp.query (spec := Spec ops) (⟨i, h⟩, wordOf ins))
      pure (wordIn outs a)
    else failure

/-- The circuit with its named sizes left unresolved: its glue reads every size expression as a run
evaluates it, in the environment of the node (`Node.run` never resolves). -/
def raw (impl : Implementation) : Implementation := { impl with sizes := [] }

/-- The shapes of a list of buffers at `κ`, evaluated as a run evaluates them. -/
def shapes (impl : Implementation) (κ : ℕ) (bufs : List String) : List (ℕ × ℕ) :=
  bufs.map fun b =>
    (((raw impl).lengthOf b).eval κ (impl.sizeEnv κ), ((raw impl).widthOf b).eval κ (impl.sizeEnv κ))

/-- Bits written when the input word is split into the algorithm's input regions, including
padding and length words. Even a short size expression may specify a large region. -/
def inputBits (impl : Implementation) (κ : ℕ) (ins : List String) : ℕ :=
  ((shapes impl κ ins).map fun s => s.1 * s.2).sum

theorem inputBits_bound (impl : Implementation) (κ : ℕ) {ins : List String} {b : String}
    (hb : b ∈ ins) : ((raw impl).lengthOf b).eval κ (impl.sizeEnv κ) *
      ((raw impl).widthOf b).eval κ (impl.sizeEnv κ) ≤ inputBits impl κ ins := by
  exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun s : ℕ × ℕ => s.1 * s.2)
    (List.mem_map_of_mem (f := fun x => (((raw impl).lengthOf x).eval κ (impl.sizeEnv κ),
      ((raw impl).widthOf x).eval κ (impl.sizeEnv κ))) hb))

/-- The run on the input word `x`, as an interactive program. -/
noncomputable def runOracle (P : Program ops) (x : List Bool) :
    ProbOracleComp (Spec ops) (List Bool) := do
  let some a := P.circuit.algorithm? P.alg | pure []
  let ins := wordIn (shapes P.circuit P.κ a.inputs) x
  let r ← (P.circuit.run P.κ handler P.alg (ins.map List.toArray)).run
  match r with
  | some ys => pure (wordOf (ys.map Array.toList |>.zip ((shapes P.circuit P.κ a.outputs).map (·.2))))
  | none => pure []

/-- The joint law of the output and the final oracle state, on input `x`, against the stateful
oracle `oracle` started at `s`. -/
noncomputable def runWith {σ : Type} (P : Program ops)
    (oracle : Fin ops × List Bool → StateT σ PMF (List Bool)) (x : List Bool) (s : σ) :
    PMF (List Bool × σ) :=
  ProbOracleComp.runWith oracle (P.runOracle x) s

/-- The output law of a program without oracles on input `x`. -/
noncomputable def run (P : Program) (x : List Bool) : PMF (List Bool) :=
  (P.runWith (σ := Unit) (fun q => q.1.elim0) x ()).map Prod.fst

/-! ### Cost -/

/-- The words of length at most `n`. -/
def shortWords (n : ℕ) : Finset (List Bool) :=
  (Finset.range (n + 1)).biUnion fun l =>
    (Finset.univ : Finset (List.Vector Bool l)).image (·.toList)

theorem mem_shortWords {w : List Bool} {n : ℕ} (h : w.length ≤ n) : w ∈ shortWords n := by
  simp only [shortWords, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and]
  exact ⟨w.length, by omega, ⟨w, rfl⟩, rfl⟩

/-- The largest charge of a query of at most `n` bits on the channel named `o`. -/
def charge (c : Fin ops × List Bool → ℕ) (o : String) (n : ℕ) : ℕ :=
  match o.toNat? with
  | some i => if h : i < ops then (shortWords n).sup fun w => c (⟨i, h⟩, w) else 0
  | none => 0

section Exact

variable (impl : Implementation) (κ : ℕ)

mutual
/-- The exact cost of a node of an expanded circuit: the steps of the implementations called and the
glue, every loop at its full count. Every executed node that is not a loop or a sequence costs at
least one step, as in the compiled machine. The glue is read on `raw impl`, so that every size
expression is evaluated in `env` exactly as the run evaluates it. -/
def exactWork : Node → (String → ℕ) → ℕ
  | .call op ps ins outs, env =>
    op.impl.steps (ps.map (·.eval κ env)) + (leafGlue (raw impl) (.call op ps ins outs)).eval κ env + 1
  | .seq ns, env => exactWorkAll ns env
  | .parallel i n b, env | .loop i n b, env =>
    ((List.range (n.eval κ env)).map fun k =>
      exactWork b (bindVar env i k) + (roundGlue (raw impl) i n b).eval κ (bindVar env i k)).sum
  | .until i m s b, env =>
    ((List.range (m.eval κ env)).map fun k =>
      exactWork b (bindVar env i k) +
        (roundGlue (raw impl) i m (.seq [b, .copy s s 1])).eval κ (bindVar env i k)).sum
  | n, env => 1 + (leafGlue (raw impl) n).eval κ env

def exactWorkAll : List Node → (String → ℕ) → ℕ
  | [], _ => 0
  | n :: ns, env => exactWork n env + exactWorkAll ns env
end

variable (ch : String → ℕ → ℕ)

mutual
/-- The charges of the queries of a node of an expanded circuit, every loop at its full count: each
oracle node pays `ch o n` for its channel `o` and its number `n` of query bits. -/
def charges : Node → (String → ℕ) → ℕ
  | .seq ns, env => chargesAll ns env
  | .parallel i n b, env | .loop i n b, env | .until i n _ b, env =>
    ((List.range (n.eval κ env)).map fun k => charges b (bindVar env i k)).sum
  | .oracle o ins _, env =>
    ch o (match ins with
      | (r, c) :: _ => c.eval κ env * widthAt impl κ env r
      | [] => 0)
  | _, _ => 0

def chargesAll : List Node → (String → ℕ) → ℕ
  | [], _ => 0
  | n :: ns, env => charges n env + chargesAll ns env
end

end Exact

/-- The description length of a size expression. -/
def sizeLen : {idx : Size.Kind} → [Fact (idx = .exact)] → Size idx → ℕ
  | _, _, .const n => 1 + Nat.size n
  | _, _, .kappa => 1
  | _, _, .var x => 1 + x.length
  | _, _, .add a b | _, _, .mul a b => 1 + sizeLen a + sizeLen b
  | _, _, .clog2 a | _, _, .pow2 a => 1 + sizeLen a
  | _, _, .nthRoot q a => 1 + Nat.size q + sizeLen a
  | _, h, .exponential .. => nomatch h.out

def indexLen (x : Index) : ℕ :=
  sizeLen x.base + (x.terms.map fun (v, c) => 1 + v.length + sizeLen c).sum

def refLen (r : Ref) : ℕ := 1 + r.buf.length + indexLen r.idx

mutual
/-- The description length of a node, with the description bound of the machine of every call. -/
def nodeLen : Node → ℕ
  | .call op ps ins outs => 1 + op.impl.size + (ps.map sizeLen).sum + ((ins ++ outs).map refLen).sum
  | .seq ns => 1 + nodeLenAll ns
  | .parallel i n b | .loop i n b => 1 + i.length + sizeLen n + nodeLen b
  | .until i m s b => 1 + i.length + sizeLen m + refLen s + nodeLen b
  | .copy d s c => 1 + refLen d + refLen s + sizeLen c
  | .select d c a b => 1 + refLen d + refLen c + refLen a + refLen b
  | .gather d b x => 1 + refLen d + b.length + refLen x
  | .oracle o ins outs => 1 + o.length + ((ins ++ outs).map fun (r, c) => refLen r + sizeLen c).sum
  | .invoke s sz bufs => 1 + s.length + (sz.map sizeLen).sum + (bufs.map (1 + ·.length)).sum

def nodeLenAll : List Node → ℕ
  | [] => 0
  | n :: ns => nodeLen n + nodeLenAll ns
end

/-- The description length of a circuit. -/
def descLen (impl : Implementation) : ℕ :=
  (impl.sizes.map fun (x, e) => 1 + x.length + sizeLen e).sum +
  (impl.buffers.map fun b => 1 + b.name.length + sizeLen b.length + sizeLen b.width).sum +
  (impl.subcircuits.map fun g => 1 + g.name.length + nodeLen g.body +
    ((g.sizeParams ++ g.bufParams).map (1 + ·.length)).sum).sum +
  (impl.algorithms.map fun a => 1 + a.name.length + nodeLen a.body +
    ((a.inputs ++ a.outputs).map (1 + ·.length)).sum).sum

/-- Program cost includes the description, input preparation and the work of the algorithm. -/
def cost (P : Program ops) : ℕ :=
  1 + descLen P.circuit + match P.circuit.algorithm? P.alg with
    | some a => inputBits P.circuit P.κ a.inputs +
        exactWork P.circuit P.κ (P.circuit.body a) (P.circuit.sizeEnv P.κ)
    | none => 0

theorem cost_eq (P : Program ops) {a : Algorithm} (ha : P.circuit.algorithm? P.alg = some a) :
    P.cost = 1 + descLen P.circuit +
      (inputBits P.circuit P.κ a.inputs + exactWork P.circuit P.κ (P.circuit.body a) (P.circuit.sizeEnv P.κ)) := by
  unfold cost
  rw [ha]

theorem exactWork_le_cost (P : Program ops) {a : Algorithm} (ha : P.circuit.algorithm? P.alg = some a) :
    exactWork P.circuit P.κ (P.circuit.body a) (P.circuit.sizeEnv P.κ) + 1 ≤ P.cost := by
  rw [P.cost_eq ha]
  omega

/-- The charges of the queries of a program, when a query is charged by `c`. -/
def queryCost (P : Program ops) (c : Fin ops × List Bool → ℕ) : ℕ :=
  match P.circuit.algorithm? P.alg with
  | some a => charges P.circuit P.κ (charge c) (P.circuit.body a) (P.circuit.sizeEnv P.κ)
  | none => 0

/-- The cost of a program when its queries are charged by `c`. -/
def costWith (P : Program ops) (c : Fin ops × List Bool → ℕ) : ℕ := P.cost + P.queryCost c

theorem one_le_cost (P : Program ops) : 1 ≤ P.cost := by
  unfold cost; omega

theorem cost_le_costWith (P : Program ops) (c : Fin ops × List Bool → ℕ) :
    P.cost ≤ P.costWith c := Nat.le_add_right _ _

theorem charge_zero : charge (ops := ops) (fun _ => 0) = fun _ _ => 0 := by
  funext o n
  unfold charge
  split
  · split
    · exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => le_rfl)
    · rfl
  · rfl

mutual
theorem charges_zero (impl : Implementation) (κ : ℕ) :
    ∀ (n : Node) (env : String → ℕ), charges impl κ (fun _ _ => 0) n env = 0
  | .seq ns, env => by rw [charges]; exact chargesAll_zero impl κ ns env
  | .parallel i n b, env | .loop i n b, env | .until i n _ b, env => by
    simp only [charges, charges_zero impl κ b, List.map_const', List.sum_replicate, smul_zero]
  | .oracle .., _ => by simp only [charges]
  | .call .., _ | .copy .., _ | .select .., _ | .gather .., _ | .invoke .., _ => by
    simp only [charges]

theorem chargesAll_zero (impl : Implementation) (κ : ℕ) :
    ∀ (ns : List Node) (env : String → ℕ), chargesAll impl κ (fun _ _ => 0) ns env = 0
  | [], _ => rfl
  | n :: ns, env => by
    rw [chargesAll, charges_zero impl κ n env, chargesAll_zero impl κ ns env]
end

@[simp] theorem queryCost_zero (P : Program ops) : P.queryCost (fun _ => 0) = 0 := by
  unfold queryCost
  split
  · rw [charge_zero, charges_zero]
  · rfl

@[simp] theorem costWith_zero (P : Program ops) : P.costWith (fun _ => 0) = P.cost := by
  simp [costWith]

/-- Without channels, nothing is charged. -/
theorem queryCost_of_ops_eq_zero (P : Program ops) (h : ops = 0) (c : Fin ops × List Bool → ℕ) :
    P.queryCost c = P.queryCost fun _ => 0 := by
  subst h
  rw [show c = fun _ => 0 from funext fun q => q.1.elim0]

/-! ### Determinism and success -/

/-- The algorithm calls no randomized Component. -/
def Deterministic (P : Program ops) : Prop :=
  ∀ o ∈ ((P.circuit.algorithm? P.alg).map fun a => (P.circuit.body a).ops).getD [], o.component.rand = 0

instance (P : Program ops) : Decidable P.Deterministic := by
  unfold Deterministic; infer_instance

/-- Probability that the program outputs `[true]` on an instance drawn from `D`. -/
noncomputable def acceptProb (A : Program) (D : PMF (List Bool)) : ℝ :=
  ((D.bind A.run) [true]).toReal

/-- Probability that the program outputs a solution of an instance drawn from `D`. -/
noncomputable def solveProb (A : Program) (D : PMF (List Bool × Set (List Bool))) : ℝ :=
  (∑' z, D z * (A.run z.1).toOuterMeasure z.2).toReal

theorem acceptProb_nonneg (A : Program) (D : PMF (List Bool)) : 0 ≤ A.acceptProb D :=
  ENNReal.toReal_nonneg

theorem acceptProb_le_one (A : Program) (D : PMF (List Bool)) : A.acceptProb D ≤ 1 := by
  unfold acceptProb
  have h := (D.bind A.run).coe_le_one [true]
  have hne : (D.bind A.run) [true] ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
  exact (ENNReal.toReal_le_toReal hne ENNReal.one_ne_top).mpr h |>.trans_eq ENNReal.toReal_one

private theorem outer_le_one {α : Type} (p : PMF α) (s : Set α) : p.toOuterMeasure s ≤ 1 :=
  (p.toOuterMeasure_mono (t := Set.univ) (Set.subset_univ _)).trans
    (le_of_eq (p.toOuterMeasure_apply_eq_one_iff Set.univ |>.mpr (Set.subset_univ _)))

theorem solveProb_nonneg (A : Program) (D : PMF (List Bool × Set (List Bool))) :
    0 ≤ A.solveProb D :=
  ENNReal.toReal_nonneg

theorem solveProb_le_one (A : Program) (D : PMF (List Bool × Set (List Bool))) :
    A.solveProb D ≤ 1 := by
  unfold solveProb
  have h : ∑' z, D z * (A.run z.1).toOuterMeasure z.2 ≤ 1 := by
    calc ∑' z, D z * (A.run z.1).toOuterMeasure z.2 ≤ ∑' z, D z :=
          tsum_le_tsum fun z => mul_le_of_le_one_right' (outer_le_one _ _)
      _ = 1 := D.tsum_coe
  have hne : ∑' z, D z * (A.run z.1).toOuterMeasure z.2 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top h
  exact (ENNReal.toReal_le_toReal hne ENNReal.one_ne_top).mpr h |>.trans_eq ENNReal.toReal_one

end Program

end SigabaNeo
