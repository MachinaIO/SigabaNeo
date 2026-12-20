import SigabaNeoDSL.Vocab.Encoding
import SigabaNeo.Trusted.Machine

/-!
# Game scripts and their interpreter

A game is a challenger written as a script (`Prog`) that talks to one adversary, an explicit
machine `A : Machine ops`. This module fixes, once, what every script means (docs/DSL.md, §3).

**Scripts.** `Prog α` is a deep embedding: one constructor per statement of the DSL.

* `sample D k`: draw a word from the law `D` (typed draws encode, then decode: `Prog.draw`);
* `send w k`: give `w` to the adversary;
* `receive k`: wait for the adversary's next message;
* `oracle memo body k`: from here on the adversary may query a new oracle (§3.4);
* `close i k`: oracle `i` stops answering;
* `log i k`: read the log of oracle `i` (its queries and answers so far, oldest first);
* `require P k`: an admissibility condition (§3.5);
* `done a`, `lose`, `fault`: the end of the script, a loss, a decoding failure of an honest
  algorithm's output;
* `ignore`: the continuation of a `receive` on a message that does not decode.

Oracle bodies are `Body`: sampling, logs, `require`, and an answer (`invalid` when the query does
not decode; the query is then answered with the empty word and not recorded).

**Interaction (§3.3).** The adversary's oracle channel `0` carries the messages: a word written on
it is the value of the pending `receive`; the script then runs to its next `receive` (or its end)
and the reply is the words sent in between (`instanceWord`: the word itself if there is one, their
tuple otherwise). A message that does not decode is ignored: the continuation is `ignore`, the
message is answered with the empty word, and the `receive` keeps waiting. Channel `i + 1` is the
`i`-th oracle declared. The adversary starts on `instanceWord (input :: sends)`, where `sends`
are the words sent before the first `receive` (so on `input` itself if there are none). When the adversary halts, its output word is the value of the pending
`receive`, if any; any later `receive` gets the empty word.

**Outcomes.** `Result.wins` (for `Prog Bool`): the script ended with `done true`, or some honest
algorithm's output failed to decode (a fault counts in the adversary's favour). `Result.guess`
(for `Prog Unit` in world `real`): on a fault, the world itself; on `lose`, "ideal"; otherwise
whether the adversary's output is `[true]`. `Result.violated`: some `require` failed.
-/

namespace SigabaNeo.DSL

open Cslib

/-- The body of an oracle: computes the answer to one query. -/
inductive Body : Type where
  /-- Answer with `w`. -/
  | answer (w : Word)
  /-- The query does not decode: answer `[]`, record nothing. -/
  | invalid
  /-- An honest algorithm's output did not decode. -/
  | fault
  /-- Draw a word from `D`. -/
  | sample (D : PMF Word) (k : Word → Body)
  /-- Read the log of oracle `i`. -/
  | log (i : ℕ) (k : List (Word × Word) → Body)
  /-- An admissibility condition. -/
  | require (P : Prop) (k : Body)

/-- A game script returning `α` (`Bool` for winning games, `Unit` for guessing games). -/
inductive Prog (α : Type) : Type where
  | done (a : α)
  | lose
  | fault
  /-- The continuation of a `receive` on a message it ignores (one that does not decode): the
  message is answered `[]` and the `receive` keeps waiting. -/
  | ignore
  | sample (D : PMF Word) (k : Word → Prog α)
  | send (w : Word) (k : Prog α)
  | receive (k : Word → Prog α)
  | oracle (memo : Bool) (body : Word → Body) (k : Prog α)
  | close (i : ℕ) (k : Prog α)
  | log (i : ℕ) (k : List (Word × Word) → Prog α)
  | require (P : Prop) (k : Prog α)

/-- A declared oracle with its log. -/
structure OracleState where
  memo : Bool
  body : Word → Body
  isOpen : Bool
  log : List (Word × Word)

/-- What the interpreter keeps besides the script: the oracles, and the two flags. -/
structure Ctx where
  oracles : List OracleState := []
  violated : Bool := false
  faulted : Bool := false

namespace Ctx

/-- The log of oracle `i` (empty if there is no such oracle). -/
def logOf (c : Ctx) (i : ℕ) : List (Word × Word) := ((c.oracles[i]?).map (·.log)).getD []

/-- Close oracle `i`. -/
def closeOracle (c : Ctx) (i : ℕ) : Ctx :=
  { c with oracles := c.oracles.modify i fun o => { o with isOpen := false } }

/-- Record a query and its answer in the log of oracle `i`. -/
def record (c : Ctx) (i : ℕ) (qa : Word × Word) : Ctx :=
  { c with oracles := c.oracles.modify i fun o => { o with log := o.log ++ [qa] } }

/-- Note that an admissibility condition failed. -/
def violate (c : Ctx) : Ctx := { c with violated := true }

open Classical in
/-- Note an admissibility condition. -/
noncomputable def check (c : Ctx) (P : Prop) : Ctx := { c with violated := c.violated || !decide P }

end Ctx

/-! ### Running a script -/

namespace Prog

variable {α : Type}

/-- The word made of the words sent at once: the word itself when there is one, otherwise their
tuple. -/
def instanceWord : List Word → Word
  | [w] => w
  | ws => encodeTuple ws

open Classical in
/-- Run the script up to its next `receive` or its end: the words sent on the way, the rest of
the script, and the context. -/
noncomputable def advance : Prog α → Ctx → PMF (List Word × Prog α × Ctx)
  | .done a, c => PMF.pure ([], .done a, c)
  | .lose, c => PMF.pure ([], .lose, c)
  | .fault, c => PMF.pure ([], .fault, { c with faulted := true })
  | .ignore, c => PMF.pure ([], .lose, c)
  | .sample D k, c => D.bind fun w => advance (k w) c
  | .send w k, c => (advance k c).map fun r => (w :: r.1, r.2)
  | .receive k, c => PMF.pure ([], .receive k, c)
  | .oracle m b k, c =>
      advance k { c with oracles := c.oracles ++ [⟨m, b, true, []⟩] }
  | .close i k, c => advance k (c.closeOracle i)
  | .log i k, c => advance (k (c.logOf i)) c
  | .require P k, c => if P then advance k c else PMF.pure ([], .lose, c.violate)

open Classical in
/-- Run the script to its end after the adversary has halted: the pending `receive` gets `out`,
later ones the empty word. -/
noncomputable def drain : Prog α → Word → Ctx → PMF (Prog α × Ctx)
  | .done a, _, c => PMF.pure (.done a, c)
  | .lose, _, c => PMF.pure (.lose, c)
  | .fault, _, c => PMF.pure (.fault, { c with faulted := true })
  | .ignore, _, c => PMF.pure (.lose, c)
  | .sample D k, out, c => D.bind fun w => drain (k w) out c
  | .send _ k, out, c => drain k out c
  | .receive k, out, c => drain (k out) [] c
  | .oracle m b k, out, c =>
      drain k out { c with oracles := c.oracles ++ [⟨m, b, true, []⟩] }
  | .close i k, out, c => drain k out (c.closeOracle i)
  | .log i k, out, c => drain (k (c.logOf i)) out c
  | .require P k, out, c => if P then drain k out c else PMF.pure (.lose, c.violate)

end Prog

namespace Body

/-- Run an oracle body: the answer (`none` for an invalid query) and the context. -/
noncomputable def eval : Body → Ctx → PMF (Option Word × Ctx)
  | .answer w, c => PMF.pure (some w, c)
  | .invalid, c => PMF.pure (none, c)
  | .fault, c => PMF.pure (some [], { c with faulted := true })
  | .sample D k, c => D.bind fun w => eval (k w) c
  | .log i k, c => eval (k (c.logOf i)) c
  | .require P k, c => eval k (c.check P)

end Body

/-- The state of the challenger while the adversary runs. -/
structure GameState (α : Type) where
  cont : Prog α
  ctx : Ctx

/-- Answer one query of oracle `i` (channel `i + 1`). -/
noncomputable def answerOracle {α : Type} (i : ℕ) (q : Word) (s : GameState α) :
    PMF (Word × GameState α) :=
  match s.ctx.oracles[i]? with
  | none => PMF.pure ([], s)
  | some o =>
    if !o.isOpen then PMF.pure ([], s) else
    match (if o.memo then o.log.lookup q else none) with
    | some a => PMF.pure (a, s)
    | none => (o.body q).eval s.ctx |>.map fun r =>
        match r.1 with
        | none => ([], { s with ctx := r.2 })
        | some a => (a, { s with ctx := r.2.record i (q, a) })

/-- The challenger as the stateful oracle of the adversary (§3.3). -/
noncomputable def handler {α : Type} {ops : ℕ} (q : Fin ops × Word) :
    StateT (GameState α) PMF Word := fun s =>
  if q.1.val = 0 then
    match s.cont with
    | .receive k => match k q.2 with
      | .ignore => PMF.pure ([], s)
      | p => (Prog.advance p s.ctx).map fun r => (Prog.instanceWord r.1, ⟨r.2.1, r.2.2⟩)
    | _ => PMF.pure ([], s)
  else answerOracle (q.1.val - 1) q.2 s

/-- The end of a run: the adversary's output, the end of the script, and the context. -/
structure Result (α : Type) where
  out : Word
  final : Prog α
  ctx : Ctx

namespace Result

variable {α : Type}

/-- Some `require` failed. -/
def violated (r : Result α) : Bool := r.ctx.violated

/-- The adversary wins a winning game: the script ended with `done true`, or an honest algorithm
faulted. -/
def wins (r : Result Bool) : Bool :=
  r.ctx.faulted || match r.final with
    | .done b => b
    | .fault => true
    | _ => false

/-- The adversary's guess in world `real` of a guessing game ("real" is `true`). -/
def guess (real : Bool) (r : Result Unit) : Bool :=
  if r.ctx.faulted then real else
    match r.final with
    | .done _ => r.out == [true]
    | .fault => real
    | _ => false

end Result

/-- The law of the result of running the script against `A`, on the public input `input`. -/
noncomputable def Prog.run {α : Type} {ops : ℕ} (g : Prog α) (input : Word) (A : Machine ops) :
    PMF (Result α) :=
  (Prog.advance g {}).bind fun r =>
    (A.runWith handler (Prog.instanceWord (input :: r.1)) (⟨r.2.1, r.2.2⟩ : GameState α)).bind
      fun o =>
        match o.2.cont with
        | .receive k => (Prog.drain (k o.1) [] o.2.ctx).map fun e => ⟨o.1, e.1, e.2⟩
        | p => PMF.pure ⟨o.1, p, o.2.ctx⟩

/-- The probability of an event. -/
noncomputable def prob {β : Type} (μ : PMF β) (E : β → Bool) : ℝ :=
  (μ.toOuterMeasure {b | E b = true}).toReal

/-- The adversary is admissible for the script: with probability `1`, no `require` fails. -/
def Prog.Admissible {α : Type} {ops : ℕ} (g : Prog α) (input : Word) (A : Machine ops) : Prop :=
  ∀ r ∈ (g.run input A).support, r.violated = false

/-- The probability that `A` wins. -/
noncomputable def Prog.winProb {ops : ℕ} (g : Prog Bool) (input : Word) (A : Machine ops) : ℝ :=
  prob (g.run input A) Result.wins

/-- The probability that `A` says "real" in world `real`. -/
noncomputable def Prog.guessProb {ops : ℕ} (g : Bool → Prog Unit) (input : Word) (A : Machine ops)
    (real : Bool) : ℝ :=
  prob ((g real).run input A) (Result.guess real)

/-! ### Typed statements

The DSL's statements on typed values, defined from the word-level constructors. -/

namespace Prog

variable {α β : Type}

/-- Draw a typed value from `D`. -/
noncomputable def draw [Encoding β] (D : PMF β) (k : β → Prog α) : Prog α :=
  .sample (D.map encode) fun w => match decode w with
    | some b => k b
    | none => .fault

/-- The rest of a script after receiving the word `w`: `k` of the value it encodes, or `ignore` if
it encodes none. -/
noncomputable def recvK [Encoding β] (k : β → Prog α) (w : Word) : Prog α :=
  match decode w with
  | some b => k b
  | none => .ignore

/-- Receive a typed value; a message that does not decode is ignored. -/
noncomputable def recv [Encoding β] (k : β → Prog α) : Prog α := .receive (recvK k)

/-- Send a typed value. -/
def give [Encoding β] (b : β) (k : Prog α) : Prog α := .send (encode b) k

end Prog

namespace Body

variable {β : Type}

/-- Draw a typed value from `D`. -/
noncomputable def draw [Encoding β] (D : PMF β) (k : β → Body) : Body :=
  .sample (D.map encode) fun w => match decode w with
    | some b => k b
    | none => .fault

/-- Decode the query as a typed value; an invalid query is answered `[]`. -/
noncomputable def args [Encoding β] (k : β → Body) (q : Word) : Body :=
  match decode q with
  | some b => k b
  | none => .invalid

/-- Answer with a typed value. -/
def reply [Encoding β] (b : β) : Body := .answer (encode b)

end Body

/-- The typed view of an oracle's log: queries read at `β`, answers as words. -/
structure OracleLog (β : Type) where
  raw : List (Word × Word)

namespace OracleLog

variable {β : Type} [Encoding β]

/-- The queries, oldest first. -/
noncomputable def queries (l : OracleLog β) : List β := l.raw.filterMap fun qa => decode qa.1

/-- The queries with their answers, oldest first. -/
noncomputable def log (l : OracleLog β) : List (β × Word) :=
  l.raw.filterMap fun qa => (decode qa.1).map (·, qa.2)

/-- The number of recorded queries. -/
def count (l : OracleLog β) : ℕ := l.raw.length

end OracleLog

open Classical in
/-- End a winning game: the adversary wins iff `P`. -/
noncomputable def Prog.winsIf (P : Prop) : Prog Bool := .done (decide P)

end SigabaNeo.DSL
