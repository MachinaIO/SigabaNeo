import SigabaNeoDSL.Vocab.Script
import Cslib.Probability.PMF

/-!
# Algorithm calls, draws and answers

An algorithm's outputs are a list of words (`Impl.run`). `Outs β` reads them as a typed tuple: a
tuple type `β₁ × (β₂ × …)` is one output per component, any other type one output. `AlgCall β`
is a call of an algorithm (or of a simulator machine) whose outputs are read at `β`.

`Drawable` lets one statement `x ← e` draw from a law (`PMF β`) or run a call (`AlgCall β`);
`Answerable` lets an oracle body end with a call, a law or a plain value.
-/

namespace SigabaNeo.DSL

open Cslib

/-- How a tuple of typed outputs is laid out as a list of words. -/
class Outs (β : Type) where
  /-- Number of outputs. -/
  arity : ℕ
  /-- The output words of a tuple. -/
  encodeOuts : β → List Word
  /-- The tuple the output words encode, if any. -/
  decodeOuts : List Word → Option β

noncomputable instance (priority := low) {β : Type} [Encoding β] : Outs β where
  arity := 1
  encodeOuts b := [encode b]
  decodeOuts
    | [w] => decode w
    | _ => none

noncomputable instance {β γ : Type} [Encoding β] [Outs γ] : Outs (β × γ) where
  arity := Outs.arity γ + 1
  encodeOuts p := encode p.1 :: Outs.encodeOuts p.2
  decodeOuts
    | w :: ws => (decode w).bind fun b => (Outs.decodeOuts ws).map (b, ·)
    | [] => none

/-- A call of an algorithm, with its outputs read at `β`. -/
structure AlgCall (β : Type) where
  /-- The law of the output words. -/
  law : PMF (List Word)

namespace AlgCall

variable {β : Type}

/-- Run algorithm `a` of `impl` on the given tuple `pw` and the encoded inputs `xs`. -/
noncomputable def ofImpl {Alg : Type} {sig : Alg → AlgSig} (impl : Impl sig) (a : Alg)
    (pw : Word) (xs : List Word) : AlgCall β :=
  ⟨impl.run a pw xs⟩

/-- Run a machine (a simulator) on the given tuple and the encoded inputs; its output word is read
as the tuple of its outputs. -/
noncomputable def ofMachine [Outs β] (M : Machine) (pw : Word) (xs : List Word) : AlgCall β :=
  ⟨(M.run (encodeTuple (pw :: xs))).map (decodeTuple (Outs.arity β))⟩

/-- A deterministic call returns `v`: its outputs are those of `v` with probability `1`. -/
def Returns [Outs β] (c : AlgCall β) (v : β) : Prop := c.law (Outs.encodeOuts v) = 1

/-- Run `f` on each element of `xs` in turn, independently; the output is the list of the results
(no output, hence a fault, if the outputs of a run do not decode). -/
noncomputable def forEach [Outs β] [Encoding β] {α : Type} (f : α → AlgCall β) (xs : List α) :
    AlgCall (List β) :=
  ⟨(xs.mapM fun x => (f x).law).map fun os =>
    match os.mapM (Outs.decodeOuts (β := β)) with
    | some bs => [encode bs]
    | none => []⟩

end AlgCall

/-- Uniform law on a finite type. -/
noncomputable def uniform (β : Type) [Fintype β] [Nonempty β] : PMF β := Cslib.Probability.PMF.uniformOfFintype β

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

noncomputable instance {β : Type} [Encoding β] : Drawable (PMF β) β where
  prog D k := Prog.draw D k
  body D k := Body.draw D k

noncomputable instance {β : Type} [Outs β] : Drawable (AlgCall β) β where
  prog c k := .sample (c.law.map encode) fun w =>
    match (decode w : Option (List Word)).bind Outs.decodeOuts with
    | some b => k b
    | none => .fault
  body c k := .sample (c.law.map encode) fun w =>
    match (decode w : Option (List Word)).bind Outs.decodeOuts with
    | some b => k b
    | none => .fault

/-- The type of the values drawn from a `γ`. The expansion of `x ← e` gives `x` this type
(`Drawable.Out (type_of% e)`), so that the variable has the type of the law it is drawn from. -/
abbrev Drawable.Out (γ : Type) {β : Type} [Drawable γ β] : Type := β

/-- What an oracle body may end with. -/
class Answerable (γ : Type) where
  /-- The answer. -/
  answer : γ → Body

noncomputable instance (priority := low) {β : Type} [Encoding β] : Answerable β where
  answer b := Body.reply b

noncomputable instance {β : Type} [Encoding β] : Answerable (PMF β) where
  answer D := Body.draw D Body.reply

noncomputable instance {β : Type} [Outs β] [Encoding β] : Answerable (AlgCall β) where
  answer c := Drawable.body c Body.reply

end SigabaNeo.DSL
