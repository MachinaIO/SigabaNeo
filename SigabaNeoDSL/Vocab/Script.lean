import SigabaNeoDSL.Vocab.Bits
import SigabaNeo.Trusted.Oracle

/-!
# Game scripts and their interpreter

A game is a challenger written as a script (`Prog`) that talks to one adversary, an explicit
machine `A : Machine ops` (or, for statistical oracle properties, any strategy). This module fixes,
once, what every script means (docs/DSL.md, §4).

**Scripts.** `Prog α` is a deep embedding: one constructor per statement of the DSL.

* `sample D k`: draw a word from the law `D` (typed draws encode, then decode: `Prog.draw`);
* `send w k`: give `w` to the adversary;
* `receive k`: wait for the adversary's next message;
* `oracle memo body k`: from here on the adversary may query a new game oracle (§4.3);
* `close i k`: game oracle `i` stops answering;
* `log i k`: read the log of game oracle `i` (the adversary's queries and answers so far, oldest
  first);
* `query i q k`: the challenger queries game oracle `i` on `q` (§4.3);
* `newVar v k`, `getVar i k`, `setVar i v k`: declare, read and assign the game variable `i`
  (§4.3), stored as bits;
* `call f k`: a step that uses the submission's oracles (§7): an algorithm or a machine that
  queries them, or a query of an oracle algorithm itself;
* `require P k`: an admissibility condition (§4.4);
* `done a`, `lose`, `fault`: the end of the script, a loss, a decoding failure of an honest
  algorithm's output;
* `ignore`: the continuation of a `receive` on a message that does not decode.

Oracle bodies are `Body`: sampling, logs, game variables, oracle steps, `require`, and an answer
(`invalid` when the query does not decode; the query is then answered with the empty word and not
recorded).

**The submission's oracles (§7.3).** `Ext` is the view the interpreter has of the oracles a
submission uses: their number of algorithms, which are public, and an implementation answering each
query with a law that depends on the earlier queries (`Ext.of`). All parties share one history of
queries (`Ctx.extLog`): the submission's algorithms, the adversary and existentially quantified
machines. Private algorithms answer only existentially quantified machines (and the games of the
oracle itself); a query of another party to a private algorithm is answered with the empty word.

**Interaction (§4.2).** The adversary's channel `0` carries the messages: a word written on it is
the value of the pending `receive`; the script then runs to its next `receive` (or its end) and the
reply is the words sent in between (`instanceWord`: the word itself if there is one, their tuple
otherwise). A message that does not decode is ignored: the continuation is `ignore`, the message is
answered with the empty word, and the `receive` keeps waiting. Channels `1, …, advOps` are the
algorithms of the submission's oracles; channel `advOps + 1 + i` is the `i`-th game oracle
declared. The adversary starts on `instanceWord (input :: sends)`, where `sends` are the words sent
before the first `receive` (so on `input` itself if there are none). When the adversary halts, its
output word is the value of the pending `receive`, if any; any later `receive` gets the empty word.

**Outcomes.** `Result.event` (for `Prog Bool`): the script ended with `done true`, or some honest
algorithm's output failed to decode (a fault counts in the adversary's favour). `Result.guess`
(for `Prog Unit` run on the argument `b`): on a fault, `b` itself; on `lose`, `false`; otherwise
whether the adversary's output is `[true]`. `Result.violated`: some `require` failed.
-/

namespace SigabaNeo.DSL

open Cslib

/-! ### The submission's oracles -/

/-- A query to the submission's oracles: the algorithm, the input, the answer. -/
abbrev ExtEntry := ℕ × Bits × Bits

/-- The submission's oracles as the interpreter sees them. -/
structure Ext where
  /-- The number of algorithms. -/
  ops : ℕ := 0
  /-- The public algorithms. -/
  isPublic : ℕ → Bool := fun _ => false
  /-- The algorithms directly callable by the adversary on oracle channels. -/
  advDirect : ℕ → Bool := isPublic
  /-- The law of the answer to a query, given the earlier queries. -/
  answer : List ExtEntry → ℕ × Bits → PMF Bits := fun _ _ => PMF.pure []
  /-- The number of channels the adversary has to the oracles: `ops`, or `0` in the games of an
  oracle's own properties. -/
  advOps : ℕ := 0

namespace Ext

/-- One query of algorithm `i` on `x` by a party that may (`priv`) or may not call private
algorithms. It is answered and recorded; a query the party may not make, or to no algorithm, is
answered with the empty word and not recorded. -/
noncomputable def query (E : Ext) (priv : Bool) (i : ℕ) (x : Bits) :
    StateT (List ExtEntry) PMF Bits := fun log =>
  if i < E.ops ∧ (priv = true ∨ E.isPublic i = true) then
    (E.answer log (i, x)).map fun a => (a, log ++ [(i, x, a)])
  else PMF.pure ([], log)

/-- Run a machine whose channel `j` is algorithm `j` of the oracles. -/
noncomputable def runMachine (E : Ext) (priv : Bool) {ops : ℕ} (M : Machine ops) (x : Bits) :
    StateT (List ExtEntry) PMF Bits := fun log =>
  M.runWith (fun q => E.query priv q.1.val q.2) x log

/-- The view of an oracle with `ops` algorithms implemented by `I`, with `advOps` adversary
channels (`0` in the oracle's own games). -/
noncomputable def ofImpl (ops : ℕ) (isPublic : Fin ops → Bool) (I : OracleImpl ops)
    (advOps : ℕ := 0) : Ext where
  ops := ops
  isPublic i := if h : i < ops then isPublic ⟨i, h⟩ else false
  answer log q := if h : q.1 < ops then
      I (log.filterMap fun e => if h : e.1 < ops then some (⟨e.1, h⟩, e.2) else none)
        (⟨q.1, h⟩, q.2)
    else PMF.pure []
  advOps := advOps

/-- The view of the oracle `O` implemented by `I`, in the games of a primitive: the adversary has a
channel to each algorithm. -/
noncomputable def of (O : Oracle) (I : OracleImpl O.ops) : Ext :=
  { ofImpl O.ops O.isPublic I O.ops with
    advDirect := fun i => if h : i < O.ops then O.advDirect ⟨i, h⟩ else false }

/-- The cost of a query of an adversary of a game: channels `1, …, O.ops` are charged by the
oracles' cost functions at `κ`, the other channels (messages, game oracles) cost nothing. -/
def advCost (O : Oracle) (κ : ℕ) {ops : ℕ} (q : Fin ops × Bits) : ℕ :=
  if h : 1 ≤ q.1.val ∧ q.1.val - 1 < O.ops then O.cost κ ⟨q.1.val - 1, h.2⟩ q.2 else 0

end Ext

/-! ### Scripts -/

/-- The body of a game oracle: computes the answer to one query. -/
inductive Body : Type where
  /-- Answer with `w`. -/
  | answer (w : Bits)
  /-- The query does not decode: answer `[]`, record nothing. -/
  | invalid
  /-- An honest algorithm's output did not decode. -/
  | fault
  /-- Draw a word from `D`. -/
  | sample (D : PMF Bits) (k : Bits → Body)
  /-- Read the log of game oracle `i`. -/
  | log (i : ℕ) (k : List (Bits × Bits) → Body)
  /-- An admissibility condition. -/
  | require (P : Prop) (k : Body)
  /-- Read game variable `i`. -/
  | getVar (i : ℕ) (k : Bits → Body)
  /-- Assign game variable `i`. -/
  | setVar (i : ℕ) (v : Bits) (k : Body)
  /-- A step that uses the submission's oracles. -/
  | call (f : Ext → StateT (List ExtEntry) PMF Bits) (k : Bits → Body)

/-- A game script returning `α` (`Bool` for event games, `Unit` for distinguishing games). -/
inductive Prog (α : Type) : Type where
  | done (a : α)
  | lose
  | fault
  /-- The continuation of a `receive` on a message it ignores (one that does not decode): the
  message is answered `[]` and the `receive` keeps waiting. -/
  | ignore
  | sample (D : PMF Bits) (k : Bits → Prog α)
  | send (w : Bits) (k : Prog α)
  | receive (k : Bits → Prog α)
  | oracle (memo : Bool) (body : Bits → Body) (k : Prog α)
  | close (i : ℕ) (k : Prog α)
  | log (i : ℕ) (k : List (Bits × Bits) → Prog α)
  | require (P : Prop) (k : Prog α)
  /-- The challenger queries game oracle `i` on `q`; `k` gets the answer. -/
  | query (i : ℕ) (q : Bits) (k : Bits → Prog α)
  /-- Declare a game variable, initially `v`. -/
  | newVar (v : Bits) (k : Prog α)
  /-- Read game variable `i`. -/
  | getVar (i : ℕ) (k : Bits → Prog α)
  /-- Assign game variable `i`. -/
  | setVar (i : ℕ) (v : Bits) (k : Prog α)
  /-- A step that uses the submission's oracles. -/
  | call (f : Ext → StateT (List ExtEntry) PMF Bits) (k : Bits → Prog α)

/-- A declared game oracle with its log. -/
structure OracleState where
  memo : Bool
  body : Bits → Body
  isOpen : Bool
  log : List (Bits × Bits)

/-- What the interpreter keeps besides the script: the game oracles, the challenger's own queries
(oracle, query, answer; kept apart from the logs, which hold the adversary's queries), the two
flags, the game variables, the submission's oracles and the history of their queries. -/
structure Ctx where
  oracles : List OracleState := []
  violated : Bool := false
  faulted : Bool := false
  asked : List (ℕ × Bits × Bits) := []
  vars : List Bits := []
  ext : Ext := {}
  extLog : List ExtEntry := []

namespace Ctx

/-- The log of game oracle `i` (empty if there is no such oracle). -/
def logOf (c : Ctx) (i : ℕ) : List (Bits × Bits) := ((c.oracles[i]?).map (·.log)).getD []

/-- Close game oracle `i`. -/
def closeOracle (c : Ctx) (i : ℕ) : Ctx :=
  { c with oracles := c.oracles.modify i fun o => { o with isOpen := false } }

/-- Record a query and its answer in the log of game oracle `i`. -/
def record (c : Ctx) (i : ℕ) (qa : Bits × Bits) : Ctx :=
  { c with oracles := c.oracles.modify i fun o => { o with log := o.log ++ [qa] } }

/-- The challenger's queries of game oracle `i` with their answers, oldest first. -/
def askedOf (c : Ctx) (i : ℕ) : List (Bits × Bits) :=
  c.asked.filterMap fun e => if e.1 = i then some e.2 else none

/-- The recorded answer to `q` at game oracle `i`, by the adversary's or the challenger's queries
(used by `memo` oracles). -/
def recorded (c : Ctx) (i : ℕ) (q : Bits) : Option Bits :=
  (c.logOf i ++ c.askedOf i).lookup q

/-- Note that an admissibility condition failed. -/
def violate (c : Ctx) : Ctx := { c with violated := true }

open Classical in
/-- Note an admissibility condition. -/
noncomputable def check (c : Ctx) (P : Prop) : Ctx := { c with violated := c.violated || !decide P }

/-- The value of game variable `i`. -/
def varOf (c : Ctx) (i : ℕ) : Bits := (c.vars[i]?).getD []

/-- Assign game variable `i`. -/
def setVarOf (c : Ctx) (i : ℕ) (v : Bits) : Ctx := { c with vars := c.vars.set i v }

/-- Run a step that uses the submission's oracles. -/
noncomputable def step (c : Ctx) (f : Ext → StateT (List ExtEntry) PMF Bits) : PMF (Bits × Ctx) :=
  (f c.ext c.extLog).map fun r => (r.1, { c with extLog := r.2 })

end Ctx

/-! ### Running a script -/

namespace Body

/-- Run an oracle body: the answer (`none` for an invalid query) and the context. -/
noncomputable def eval : Body → Ctx → PMF (Option Bits × Ctx)
  | .answer w, c => PMF.pure (some w, c)
  | .invalid, c => PMF.pure (none, c)
  | .fault, c => PMF.pure (some [], { c with faulted := true })
  | .sample D k, c => D.bind fun w => eval (k w) c
  | .log i k, c => eval (k (c.logOf i)) c
  | .require P k, c => eval k (c.check P)
  | .getVar i k, c => eval (k (c.varOf i)) c
  | .setVar i v k, c => eval k (c.setVarOf i v)
  | .call f k, c => (c.step f).bind fun r => eval (k r.1) r.2

end Body

/-- The challenger queries game oracle `i` on `q` (§4.3). A `memo` oracle gives the recorded answer
if `q` was asked before (by either party); otherwise the body runs. The query is kept in
`Ctx.asked`, not in the oracle's log, and is answered even after `close`. An invalid query, or an
oracle that does not exist, gets the empty word. -/
noncomputable def Ctx.ask (c : Ctx) (i : ℕ) (q : Bits) : PMF (Bits × Ctx) :=
  match c.oracles[i]? with
  | none => PMF.pure ([], c)
  | some o =>
    match (if o.memo then c.recorded i q else none) with
    | some a => PMF.pure (a, c)
    | none => (o.body q).eval c |>.map fun r =>
        match r.1 with
        | none => ([], r.2)
        | some a => (a, { r.2 with asked := r.2.asked ++ [(i, q, a)] })

namespace Prog

variable {α : Type}

/-- The word made of the words sent at once: the word itself when there is one, otherwise their
tuple. -/
def instanceWord : List Bits → Bits
  | [w] => w
  | ws => encodeTuple ws

open Classical in
/-- Run the script up to its next `receive` or its end: the words sent on the way, the rest of
the script, and the context. -/
noncomputable def advance : Prog α → Ctx → PMF (List Bits × Prog α × Ctx)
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
  | .query i q k, c => (c.ask i q).bind fun r => advance (k r.1) r.2
  | .newVar v k, c => advance k { c with vars := c.vars ++ [v] }
  | .getVar i k, c => advance (k (c.varOf i)) c
  | .setVar i v k, c => advance k (c.setVarOf i v)
  | .call f k, c => (c.step f).bind fun r => advance (k r.1) r.2

open Classical in
/-- Run the script to its end after the adversary has halted: the pending `receive` gets `out`,
later ones the empty word. -/
noncomputable def drain : Prog α → Bits → Ctx → PMF (Prog α × Ctx)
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
  | .query i q k, out, c => (c.ask i q).bind fun r => drain (k r.1) out r.2
  | .newVar v k, out, c => drain k out { c with vars := c.vars ++ [v] }
  | .getVar i k, out, c => drain (k (c.varOf i)) out c
  | .setVar i v k, out, c => drain k out (c.setVarOf i v)
  | .call f k, out, c => (c.step f).bind fun r => drain (k r.1) out r.2

end Prog

/-- The state of the challenger while the adversary runs. -/
structure GameState (α : Type) where
  cont : Prog α
  ctx : Ctx

/-- Answer one query of game oracle `i`. -/
noncomputable def answerOracle {α : Type} (i : ℕ) (q : Bits) (s : GameState α) :
    PMF (Bits × GameState α) :=
  match s.ctx.oracles[i]? with
  | none => PMF.pure ([], s)
  | some o =>
    if !o.isOpen then PMF.pure ([], s) else
    match (if o.memo then s.ctx.recorded i q else none) with
    | some a => PMF.pure (a, s)
    | none => (o.body q).eval s.ctx |>.map fun r =>
        match r.1 with
        | none => ([], { s with ctx := r.2 })
        | some a => (a, { s with ctx := r.2.record i (q, a) })

/-- The adversary queries algorithm `i` of the submission's oracles (direct public ones only). -/
noncomputable def answerExt {α : Type} (i : ℕ) (q : Bits) (s : GameState α) :
    PMF (Bits × GameState α) :=
  (Ext.query { s.ctx.ext with isPublic := s.ctx.ext.advDirect } false i q s.ctx.extLog).map fun r =>
    (r.1, { s with ctx := { s.ctx with extLog := r.2 } })

/-- The challenger as the stateful oracle of the adversary (§4.2). -/
noncomputable def handler {α : Type} {ops : ℕ} (q : Fin ops × Bits) :
    StateT (GameState α) PMF Bits := fun s =>
  if q.1.val = 0 then
    match s.cont with
    | .receive k => match k q.2 with
      | .ignore => PMF.pure ([], s)
      | p => (Prog.advance p s.ctx).map fun r => (Prog.instanceWord r.1, ⟨r.2.1, r.2.2⟩)
    | _ => PMF.pure ([], s)
  else if q.1.val ≤ s.ctx.ext.advOps then answerExt (q.1.val - 1) q.2 s
  else answerOracle (q.1.val - 1 - s.ctx.ext.advOps) q.2 s

/-- The end of a run: the adversary's output, the end of the script, and the context. -/
structure Result (α : Type) where
  out : Bits
  final : Prog α
  ctx : Ctx

namespace Result

variable {α : Type}

/-- Some `require` failed. -/
def violated (r : Result α) : Bool := r.ctx.violated

/-- The event of an event game holds: the script ended with `done true`, or an honest algorithm
faulted. -/
def event (r : Result Bool) : Bool :=
  r.ctx.faulted || match r.final with
    | .done b => b
    | .fault => true
    | _ => false

/-- The adversary's guess, correct or not, in a distinguishing game run on `b`: `[true]` means
"the argument is `true`". On a fault the guess is `b` (counted for the adversary); on a loss,
`false`. -/
def guess (b : Bool) (r : Result Unit) : Bool :=
  if r.ctx.faulted then b else
    match r.final with
    | .done _ => r.out == [true]
    | .fault => b
    | _ => false

end Result

/-- An adversary strategy with `ops` channels: on its input, a program of queries ending with its
output. Statistical oracle properties quantify over all strategies, including machines
(`Prog.run`). -/
abbrev Strategy (ops : ℕ) := Bits → ProbOracleComp (fun _ : Fin ops × Bits => Bits) Bits

/-- The end of a run, after the adversary's output and the state of the challenger. -/
noncomputable def finish {α : Type} (o : Bits × GameState α) : PMF (Result α) :=
  match o.2.cont with
  | .receive k => (Prog.drain (k o.1) [] o.2.ctx).map fun e => ⟨o.1, e.1, e.2⟩
  | p => PMF.pure ⟨o.1, p, o.2.ctx⟩

/-- The law of the result of running the script against the strategy `S`, on the public input
`input`, with the submission's oracles `E`. -/
noncomputable def Prog.runStrategy {α : Type} {ops : ℕ} (g : Prog α) (input : Bits)
    (S : Strategy ops) (E : Ext := {}) : PMF (Result α) :=
  (Prog.advance g { ext := E }).bind fun r =>
    (ProbOracleComp.runWith handler (S (Prog.instanceWord (input :: r.1)))
      (⟨r.2.1, r.2.2⟩ : GameState α)).bind finish

/-- The law of the result of running the script against `A`, on the public input `input`, with the
submission's oracles `E`. -/
noncomputable def Prog.run {α : Type} {ops : ℕ} (g : Prog α) (input : Bits) (A : Machine ops)
    (E : Ext := {}) : PMF (Result α) :=
  (Prog.advance g { ext := E }).bind fun r =>
    (A.runWith handler (Prog.instanceWord (input :: r.1)) (⟨r.2.1, r.2.2⟩ : GameState α)).bind
      fun o =>
        match o.2.cont with
        | .receive k => (Prog.drain (k o.1) [] o.2.ctx).map fun e => ⟨o.1, e.1, e.2⟩
        | p => PMF.pure ⟨o.1, p, o.2.ctx⟩

/-- A machine is a strategy. -/
theorem Prog.run_eq_runStrategy {α : Type} {ops : ℕ} (g : Prog α) (input : Bits)
    (A : Machine ops) (E : Ext) :
    g.run input A E = g.runStrategy input (fun x => A.machine.runOracle A.time x) E := by
  unfold Prog.run Prog.runStrategy Machine.runWith finish
  rfl

/-- The probability of an event. -/
noncomputable def prob {β : Type} (μ : PMF β) (E : β → Bool) : ℝ :=
  (μ.toOuterMeasure {b | E b = true}).toReal

/-- The adversary is admissible for the script: with probability `1`, no `require` fails. -/
def Prog.Admissible {α : Type} {ops : ℕ} (g : Prog α) (input : Bits) (A : Machine ops)
    (E : Ext := {}) : Prop :=
  ∀ r ∈ (g.run input A E).support, r.violated = false

/-- The probability that the event of an event game holds. -/
noncomputable def Prog.eventProb {ops : ℕ} (g : Prog Bool) (input : Bits) (A : Machine ops)
    (E : Ext := {}) : ℝ :=
  prob (g.run input A E) Result.event

/-- The probability that `A` outputs `[true]` (guesses `true`) in the game run on `b`. -/
noncomputable def Prog.guessProb {ops : ℕ} (g : Bool → Prog Unit) (input : Bits)
    (A : Machine ops) (b : Bool) (E : Ext := {}) : ℝ :=
  prob ((g b).run input A E) (Result.guess b)

/-! ### Typed statements

The DSL's statements on typed values, defined from the word-level constructors. -/

namespace Prog

variable {α β : Type}

/-- Draw a typed value from `D`. -/
noncomputable def draw [HasBits β] (D : PMF β) (k : β → Prog α) : Prog α :=
  .sample (D.map bits) fun w => match fromBits w with
    | some b => k b
    | none => .fault

/-- The rest of a script after receiving the word `w`: `k` of the value it encodes, or `ignore` if
it encodes none. -/
noncomputable def recvK [HasBits β] (k : β → Prog α) (w : Bits) : Prog α :=
  match fromBits w with
  | some b => k b
  | none => .ignore

/-- Receive a typed value; a message that does not decode is ignored. -/
noncomputable def recv [HasBits β] (k : β → Prog α) : Prog α := .receive (recvK k)

/-- Send a typed value. -/
def give [HasBits β] (b : β) (k : Prog α) : Prog α := .send (bits b) k

/-- The challenger queries game oracle `i` on a typed value and reads the answer at `γ`; an answer
that does not decode is a fault (§4.3). -/
noncomputable def ask {γ : Type} [HasBits β] [HasBits γ] (i : ℕ) (x : β) (k : γ → Prog α) :
    Prog α :=
  .query i (bits x) fun w => match fromBits w with
    | some a => k a
    | none => .fault

/-- The challenger queries game oracle `i` on `x 0`, …, `x (m-1)`, in this order. -/
noncomputable def askEach {γ : Type} [HasBits β] [HasBits γ] (i : ℕ) :
    (m : ℕ) → (Fin m → β) → ((Fin m → γ) → Prog α) → Prog α
  | 0, _, k => k Fin.elim0
  | m + 1, x, k => ask i (x 0) fun a => askEach i m (fun j => x j.succ) fun r => k (Fin.cons a r)

/-- Declare a typed game variable. -/
def var [HasBits β] (v : β) (k : Prog α) : Prog α := .newVar (bits v) k

/-- Read a typed game variable (a value that does not decode is a fault; the DSL never stores
one). -/
noncomputable def readVar [HasBits β] (i : ℕ) (k : β → Prog α) : Prog α :=
  .getVar i fun w => match fromBits w with
    | some b => k b
    | none => .fault

/-- Assign a typed game variable. -/
def assign [HasBits β] (i : ℕ) (v : β) (k : Prog α) : Prog α := .setVar i (bits v) k

end Prog

namespace Body

variable {β : Type}

/-- Draw a typed value from `D`. -/
noncomputable def draw [HasBits β] (D : PMF β) (k : β → Body) : Body :=
  .sample (D.map bits) fun w => match fromBits w with
    | some b => k b
    | none => .fault

/-- Decode the query as a typed value; an invalid query is answered `[]`. -/
noncomputable def args [HasBits β] (k : β → Body) (q : Bits) : Body :=
  match fromBits q with
  | some b => k b
  | none => .invalid

/-- Answer with a typed value. -/
def reply [HasBits β] (b : β) : Body := .answer (bits b)

/-- Read a typed game variable. -/
noncomputable def readVar [HasBits β] (i : ℕ) (k : β → Body) : Body :=
  .getVar i fun w => match fromBits w with
    | some b => k b
    | none => .fault

/-- Assign a typed game variable. -/
def assign [HasBits β] (i : ℕ) (v : β) (k : Body) : Body := .setVar i (bits v) k

end Body

/-- The typed view of a game oracle's log: queries read at `β`, answers as words. -/
structure OracleLog (β : Type) where
  raw : List (Bits × Bits)

namespace OracleLog

variable {β : Type} [HasBits β]

/-- The queries, oldest first. -/
noncomputable def queries (l : OracleLog β) : List β := l.raw.filterMap fun qa => fromBits qa.1

/-- The queries with their answers, oldest first. -/
noncomputable def log (l : OracleLog β) : List (β × Bits) :=
  l.raw.filterMap fun qa => (fromBits qa.1).map (·, qa.2)

/-- The number of recorded queries. -/
def count (l : OracleLog β) : ℕ := l.raw.length

end OracleLog

open Classical in
/-- End an event game with the event `P`. -/
noncomputable def Prog.ret (P : Prop) : Prog Bool := .done (decide P)

end SigabaNeo.DSL
