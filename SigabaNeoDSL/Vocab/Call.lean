import SigabaNeoDSL.Vocab.Script
import Cslib.Probability.PMF

/-!
# Algorithm calls, draws and answers

An algorithm's outputs are a list of words (`Impl.run`). `Outs β` reads them as a typed tuple: a
tuple type `β₁ × (β₂ × …)` is one output per component, any other type one output.

* `AlgCall β`: a call that uses no oracle, given by the law of its output words.
* `Call β`: a call of an algorithm, of a machine argument of a game, or of an oracle algorithm,
  with its outputs read at `β`. Without oracles (`ops = 0`) it is an `AlgCall`; otherwise it is a
  step on the shared history of the submission's oracles (`Prog.call`).

`Drawable` lets one statement `x ← e` draw from a law (`PMF β`) or run a call; `Answerable` lets an
oracle body end with a call, a law or a plain value.
-/

namespace SigabaNeo.DSL

open Cslib

/-- How a tuple of typed outputs is laid out as a list of words. -/
class Outs (β : Type) where
  /-- Number of outputs. -/
  arity : ℕ
  /-- The output words of a tuple. -/
  encodeOuts : β → List Bits
  /-- The tuple the output words encode, if any. -/
  decodeOuts : List Bits → Option β

noncomputable instance (priority := low) {β : Type} [HasBits β] : Outs β where
  arity := 1
  encodeOuts b := [bits b]
  decodeOuts
    | [w] => fromBits w
    | _ => none

noncomputable instance {β γ : Type} [HasBits β] [Outs γ] : Outs (β × γ) where
  arity := Outs.arity γ + 1
  encodeOuts p := bits p.1 :: Outs.encodeOuts p.2
  decodeOuts
    | w :: ws => (fromBits w).bind fun b => (Outs.decodeOuts ws).map (b, ·)
    | [] => none

/-- A call that uses no oracle, with its outputs read at `β`. -/
structure AlgCall (β : Type) where
  /-- The law of the output words. -/
  law : PMF (List Bits)

namespace AlgCall

variable {β : Type}

/-- Run algorithm `a` of `impl` on the given tuple `pw` and the encoded inputs `xs`. -/
noncomputable def ofImpl {Alg : Type} {sig : Alg → AlgSig} (impl : Impl sig) (a : Alg)
    (pw : Bits) (xs : List Bits) : AlgCall β :=
  ⟨impl.run a pw xs⟩

/-- Run a machine (a machine argument of a game) on the given tuple and the encoded inputs; its
output word is read as the tuple of its outputs. -/
noncomputable def ofProgram [Outs β] (M : Program) (pw : Bits) (xs : List Bits) : AlgCall β :=
  ⟨(M.run (encodeTuple (pw :: xs))).map (decodeTuple (Outs.arity β))⟩

/-- A deterministic call returns `v`: its outputs are those of `v` with probability `1`. -/
def Returns [Outs β] (c : AlgCall β) (v : β) : Prop := c.law (Outs.encodeOuts v) = 1

/-- Run `f` on each element of `xs` in turn, independently; the output is the list of the results
(no output, hence a fault, if the outputs of a run do not decode). -/
noncomputable def forEach [Outs β] [HasBits β] {α : Type} (f : α → AlgCall β) (xs : List α) :
    AlgCall (List β) :=
  ⟨(xs.mapM fun x => (f x).law).map fun os =>
    match os.mapM (Outs.decodeOuts (β := β)) with
    | some bs => [bits bs]
    | none => []⟩

end AlgCall

/-- A call of an algorithm, of a machine argument of a game, or of an oracle algorithm, with its
outputs read at `β`. -/
inductive Call (β : Type) where
  /-- A call that uses no oracle. -/
  | pure (c : AlgCall β)
  /-- A step on the shared history of the submission's oracles, with the output words. -/
  | ext (f : Ext → StateT (List ExtEntry) PMF (List Bits))

namespace Call

variable {β : Type}

/-- Run algorithm `a` of `impl` on the given tuple `pw` and the encoded inputs `xs`. With oracle
channels, the machine queries the submission's oracles (public algorithms only). -/
noncomputable def ofImpl {Alg : Type} {sig : Alg → AlgSig} :
    {ops : ℕ} → Impl sig ops → Alg → Bits → List Bits → Call β
  | 0, impl, a, pw, xs => .pure (AlgCall.ofImpl impl a pw xs)
  | _ + 1, impl, a, pw, xs => .ext fun E log =>
      (E.runProgram false (impl.program a) (encodeTuple (pw :: xs)) log).map fun r =>
        (decodeTuple (sig a).outputs.length r.1, r.2)

/-- Run an existentially quantified machine on the given tuple and the encoded inputs; with oracle
channels, it may call the private algorithms of the submission's oracles too (§5.2). -/
noncomputable def ofProgram [Outs β] : {ops : ℕ} → Program ops → Bits → List Bits → Call β
  | 0, M, pw, xs => .pure (AlgCall.ofProgram M pw xs)
  | _ + 1, M, pw, xs => .ext fun E log =>
      (E.runProgram true M (encodeTuple (pw :: xs)) log).map fun r =>
        (decodeTuple (Outs.arity β) r.1, r.2)

/-- Query algorithm `i` of the oracle on `x`, as the oracle's own games do; the answer is one
output. -/
noncomputable def oracle (i : ℕ) (x : Bits) : Call β :=
  .ext fun E log => (E.query true i x log).map fun r => ([r.1], r.2)

/-- Query public algorithm `i` of the oracle on `x` (private algorithms answer `[]`). -/
noncomputable def publicOracle (i : ℕ) (x : Bits) : Call β :=
  .ext fun E log => (E.query false i x log).map fun r => ([r.1], r.2)

/-- The step of a call on the shared history of the oracles. -/
noncomputable def run : Call β → Ext → StateT (List ExtEntry) PMF (List Bits)
  | .pure c, _ => fun log => c.law.map (·, log)
  | .ext f, E => f E

/-- Run a call against a custom oracle view `E'`, without exposing or mutating the enclosing
oracle history. -/
noncomputable def withOracle (E' : Ext) (c : Call β) : Call β :=
  .ext fun _ log => (c.run E' []).map fun (ys, _) => (ys, log)

open Classical in
/-- Run `f` on each element of `xs` in turn; the output is the list of the results (no output,
hence a fault, if the outputs of a run do not decode). Oracle-free calls stay oracle-free. -/
noncomputable def forEach [Outs β] [HasBits β] {α : Type} (f : α → Call β) (xs : List α) :
    Call (List β) :=
  if ∀ x ∈ xs, ∃ c, f x = .pure c then
    .pure (AlgCall.forEach (fun x => match f x with | .pure c => c | .ext _ => ⟨PMF.pure []⟩) xs)
  else .ext fun E => do
    let os ← xs.mapM fun x => (f x).run E
    return (match os.mapM (Outs.decodeOuts (β := β)) with
      | some bs => [bits bs]
      | none => [])

/-- A deterministic call returns `v`: its outputs are those of `v` with probability `1`, whatever
the oracles and their history. -/
def Returns [Outs β] : Call β → β → Prop
  | .pure c, v => c.Returns v
  | .ext f, v => ∀ E log, ((f E log).map Prod.fst) (Outs.encodeOuts v) = 1

end Call

/-- Uniform law on a finite type. -/
noncomputable def uniform (β : Type) [Fintype β] [Nonempty β] : PMF β :=
  Cslib.Probability.PMF.uniformOfFintype β

/-- `k` independent draws from `D`. -/
noncomputable def iid {β : Type} (D : PMF β) : (k : ℕ) → PMF (Fin k → β)
  | 0 => PMF.pure Fin.elim0
  | k + 1 => D.bind fun x => (iid D k).map (Fin.cons x)

/-- Values that a statement `x ← e` can draw from. -/
class Drawable (γ : Type) (β : outParam Type) where
  /-- The statement in a script. -/
  prog {α : Type} : γ → (β → Prog α) → Prog α
  /-- The statement in an oracle body. -/
  body : γ → (β → Body) → Body

noncomputable instance {β : Type} [HasBits β] : Drawable (PMF β) β where
  prog D k := Prog.draw D k
  body D k := Body.draw D k

noncomputable instance {β : Type} [Outs β] : Drawable (AlgCall β) β where
  prog c k := .sample (c.law.map bits) fun w =>
    match (fromBits w : Option (List Bits)).bind Outs.decodeOuts with
    | some b => k b
    | none => .fault
  body c k := .sample (c.law.map bits) fun w =>
    match (fromBits w : Option (List Bits)).bind Outs.decodeOuts with
    | some b => k b
    | none => .fault

/-- The step of a call that uses the oracles, its output words as one word. -/
noncomputable def Call.step (f : Ext → StateT (List ExtEntry) PMF (List Bits)) :
    Ext → StateT (List ExtEntry) PMF Bits :=
  fun E log => (f E log).map fun r => (bits r.1, r.2)

noncomputable instance {β : Type} [Outs β] : Drawable (Call β) β where
  prog c k := match c with
    | .pure c => Drawable.prog c k
    | .ext f => .call (Call.step f) fun w =>
      match (fromBits w : Option (List Bits)).bind Outs.decodeOuts with
      | some b => k b
      | none => .fault
  body c k := match c with
    | .pure c => Drawable.body c k
    | .ext f => .call (Call.step f) fun w =>
      match (fromBits w : Option (List Bits)).bind Outs.decodeOuts with
      | some b => k b
      | none => .fault

/-- The type of the values drawn from a `γ`. The expansion of `x ← e` gives `x` this type
(`Drawable.Out (type_of% e)`), so that the variable has the type of the law it is drawn from. -/
abbrev Drawable.Out (γ : Type) {β : Type} [Drawable γ β] : Type := β

/-- What an oracle body may end with. -/
class Answerable (γ : Type) where
  /-- The answer. -/
  answer : γ → Body

noncomputable instance (priority := low) {β : Type} [HasBits β] : Answerable β where
  answer b := Body.reply b

noncomputable instance {β : Type} [HasBits β] : Answerable (PMF β) where
  answer D := Body.draw D Body.reply

noncomputable instance {β : Type} [Outs β] [HasBits β] : Answerable (AlgCall β) where
  answer c := Drawable.body c Body.reply

noncomputable instance {β : Type} [Outs β] [HasBits β] : Answerable (Call β) where
  answer c := Drawable.body c Body.reply

/-- A body is its own answer (the branches of `if` and `match` in oracle bodies). -/
instance : Answerable Body where
  answer b := b

end SigabaNeo.DSL
