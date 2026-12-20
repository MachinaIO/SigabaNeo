import Lean
import SigabaNeoDSL.Vocab.Spec

/-!
# The script language (docs/DSL.md, §3)

Statements (`sgb_stmt`), oracle bodies, and their translation into `Prog`/`Body` values. The
translation is a direct transcription: one statement, one constructor (or one typed helper of
`SigabaNeoDSL.Vocab`).

| Statement | Translation |
| --- | --- |
| `p ← $ T` | `Drawable.prog (uniform T) fun p => …` |
| `p ← receive` | `Prog.recv fun p => …` |
| `p ← e` | `Drawable.prog e fun p => …` (a law or an algorithm call) |
| `let x := e` | `let x := e; …` |
| `send e` | `Prog.give e …` |
| `require P` | `Prog.require P …` |
| `wins if P` | `Prog.winsIf P` (last statement of a winning game) |
| `oracle O (x : T) … [memo] [limit q] := body` | `Prog.oracle memo (…) …` |
| `close O` | `Prog.close i …` |

In every statement after the declaration of an oracle `O`, `O.queries`, `O.log` and `O.count`
read its log at that point (`Prog.log i fun l => …`).
-/

namespace SigabaNeo.DSL.Surface

open Lean

declare_syntax_cat sgb_stmt (behavior := both)
declare_syntax_cat sgb_bitem (behavior := both)

/-- A typed name: `x` (a word) or `x : T`. -/
syntax sgbVar := ident (" : " term)?
/-- An oracle argument. -/
syntax sgbArg := "(" ident " : " term ")"

syntax (name := bUniform) term:max " ← " "$ " term : sgb_bitem
syntax (name := bDraw) term:max " ← " term : sgb_bitem
syntax (name := bLet) "let " ident " := " term : sgb_bitem
syntax (name := bRequire) &"require " term : sgb_bitem

/-- An item of an oracle body: a statement, or the final answer. -/
syntax sgbBodyItem := atomic(sgb_bitem) <|> term

syntax (name := sUniform) term:max " ← " "$ " term : sgb_stmt
syntax (name := sDraw) term:max " ← " term : sgb_stmt
syntax (name := sLet) "let " ident " := " term : sgb_stmt
syntax (name := sSend) &"send " term : sgb_stmt
syntax (name := sRequire) &"require " term : sgb_stmt
syntax (name := sWins) &"wins " "if " term : sgb_stmt
syntax (name := sClose) &"close " ident : sgb_stmt
syntax (name := sOracle) &"oracle " ident (ppSpace sgbArg)* (&" memo")? (&" limit " term:max)?
  (&" once")? " := " sepBy1(sgbBodyItem, "; ") : sgb_stmt
syntax (name := sSimulator) &"simulator " ident "(" sgbVar,* ")" " → " "(" sgbVar,* ")" : sgb_stmt

/-- A script: statements, one per line (or separated by `;`). -/
syntax sgbScript := many1Indent(sgb_stmt ";"?)

/-- The kind of game a script describes. -/
inductive Kind where
  /-- Ends with `wins if`. -/
  | win
  /-- A guessing game: the adversary's final output is its guess. -/
  | guess
  deriving BEq

/-- An oracle declared so far. -/
structure OInfo where
  name : Name
  idx : Nat
  argTy : Term

/-- The type of a typed name (`Word` by default). -/
def varType (v : TSyntax ``sgbVar) : MacroM Term := do
  if v.raw[1].getNumArgs == 2 then return ⟨v.raw[1][1]⟩
  `(SigabaNeo.DSL.Word)

/-- The name of a typed name. -/
def varName (v : TSyntax ``sgbVar) : Ident := ⟨v.raw[0]⟩

/-- `T₁ × (T₂ × …)`, or `Unit` for none. -/
def tupleType (ts : Array Term) : MacroM Term := do
  if ts.isEmpty then `(Unit) else
  ts.pop.foldrM (fun t acc => `($t × $acc)) ts.back!

/-- `(x₁, (x₂, …))` as a pattern. -/
def tuplePat (xs : Array Term) : MacroM Term := do
  if xs.isEmpty then `(()) else
  xs.pop.foldrM (fun x acc => `(($x, $acc))) xs.back!

/-- `fun p => k`, matching when the pattern is not a plain or typed name. -/
def lam (p : Term) (k : Term) : MacroM Term := do
  if p.raw.isIdent then `(fun $(⟨p.raw⟩):ident => $k)
  else match p with
    | `(($x:ident : $t)) => `(fun ($x : $t) => $k)
    | _ => `(fun sgbV => match sgbV with | $p:term => $k)

/-- `fun p => k` for `p ← src`: an untyped variable gets the type of the values drawn from `src`. -/
def lamFrom (src : Term) (p : Term) (k : Term) : MacroM Term := do
  if p.raw.isIdent then
    `(fun ($(⟨p.raw⟩):ident : SigabaNeo.DSL.Drawable.Out (type_of% $src)) => $k)
  else match p with
    | `(($x:ident : $t)) => `(fun ($x : $t) => $k)
    | _ => `(fun (sgbV : SigabaNeo.DSL.Drawable.Out (type_of% $src)) => match sgbV with | $p:term => $k)

/-- The log variable of oracle `i`. -/
def logVar (i : Nat) : Ident := mkIdent (Name.mkSimple s!"sgbLog{i}")

/-- Replace `O.queries`, `O.log`, `O.count` by reads of the log variables; the oracles read. -/
def readLogs (os : Array OInfo) (stx : Syntax) : MacroM (Syntax × Array OInfo) := do
  let isField (o : OInfo) (n : Name) : Bool :=
    n == o.name ++ `queries || n == o.name ++ `log || n == o.name ++ `count
  let mut found : Array OInfo := #[]
  for o in os do
    if (stx.find? fun s => s.isIdent && isField o s.getId.eraseMacroScopes).isSome then
      found := found.push o
  let stx' ← stx.replaceM fun s => do
    if s.isIdent then
      let n := s.getId.eraseMacroScopes
      for o in found do
        if isField o n then
          let v := logVar o.idx
          let field := n.getString!
          if field == "queries" then
            return some (← `((SigabaNeo.DSL.OracleLog.queries (β := $o.argTy) ⟨$v⟩))).raw
          if field == "log" then
            return some (← `((SigabaNeo.DSL.OracleLog.log (β := $o.argTy) ⟨$v⟩))).raw
          if field == "count" then
            return some (← `((SigabaNeo.DSL.OracleLog.count (β := $o.argTy) ⟨$v⟩))).raw
    return none
  return (stx', found)

/-- Wrap `k` in reads of the logs of `found` (in a script). -/
def wrapLogsProg (found : Array OInfo) (k : Term) : MacroM Term :=
  found.foldrM (fun o acc => do
    `(SigabaNeo.DSL.Prog.log $(quote o.idx) fun $(logVar o.idx):ident => $acc)) k

/-- Wrap `k` in reads of the logs of `found` (in an oracle body). -/
def wrapLogsBody (found : Array OInfo) (k : Term) : MacroM Term :=
  found.foldrM (fun o acc => do
    `(SigabaNeo.DSL.Body.log $(quote o.idx) fun $(logVar o.idx):ident => $acc)) k

/-- An oracle body. -/
partial def transBody (os : Array OInfo) (items : List Syntax) : MacroM Term := do
  match items with
  | [] => Macro.throwError "an oracle body ends with its answer"
  | [it] =>
    let (it, found) ← readLogs os it
    if it.getKind == choiceKind || it.getKind.toString.startsWith "SigabaNeo.DSL.Surface.b" then
      Macro.throwErrorAt it "an oracle body ends with its answer (a term)"
    wrapLogsBody found (← `(SigabaNeo.DSL.Answerable.answer $(⟨it⟩)))
  | it :: rest =>
    let (it, found) ← readLogs os it
    let k ← transBody os rest
    let t ← match it.getKind with
      | ``bUniform => do
        let src ← `(SigabaNeo.DSL.uniform $(⟨it[3]⟩))
        `(SigabaNeo.DSL.Drawable.body $src $(← lamFrom src ⟨it[0]⟩ k))
      | ``bDraw => do `(SigabaNeo.DSL.Drawable.body $(⟨it[2]⟩) $(← lamFrom ⟨it[2]⟩ ⟨it[0]⟩ k))
      | ``bLet => do `(let $(⟨it[1]⟩):ident := $(⟨it[3]⟩); $k)
      | ``bRequire => do `(SigabaNeo.DSL.Body.require $(⟨it[1]⟩) $k)
      | _ => Macro.throwErrorAt it "only the last item of an oracle body is its answer"
    wrapLogsBody found t

/-- The number of oracles a script declares. -/
def countOracles (ss : Array Syntax) : Nat := (ss.filter (·.getKind == ``sOracle)).size

/-- A script, as a `Prog` term. -/
partial def transStmts (kind : Kind) (os : Array OInfo) (ss : List Syntax) : MacroM Term := do
  match ss with
  | [] =>
    if kind == .guess then `(SigabaNeo.DSL.Prog.done ())
    else Macro.throwError "a winning game ends with `wins if …`"
  | s :: rest =>
    let (s, found) ← readLogs os s
    let t ← match s.getKind with
      | ``sUniform => do
        let src ← `(SigabaNeo.DSL.uniform $(⟨s[3]⟩))
        `(SigabaNeo.DSL.Drawable.prog $src $(← lamFrom src ⟨s[0]⟩ (← transStmts kind os rest)))
      | ``sDraw => do
        let rhs := s[2]
        if rhs.isIdent && rhs.getId.eraseMacroScopes == `receive then
          `(SigabaNeo.DSL.Prog.recv $(← lam ⟨s[0]⟩ (← transStmts kind os rest)))
        else
          `(SigabaNeo.DSL.Drawable.prog $(⟨rhs⟩)
            $(← lamFrom ⟨rhs⟩ ⟨s[0]⟩ (← transStmts kind os rest)))
      | ``sLet => do `(let $(⟨s[1]⟩):ident := $(⟨s[3]⟩); $(← transStmts kind os rest))
      | ``sSend => do `(SigabaNeo.DSL.Prog.give $(⟨s[1]⟩) $(← transStmts kind os rest))
      | ``sRequire => do `(SigabaNeo.DSL.Prog.require $(⟨s[1]⟩) $(← transStmts kind os rest))
      | ``sWins => do
        unless rest.isEmpty do Macro.throwErrorAt s "`wins if` ends the script"
        unless kind == .win do Macro.throwErrorAt s "`wins if` is only for winning games"
        `(SigabaNeo.DSL.Prog.winsIf $(⟨s[2]⟩))
      | ``sClose => do
        let n := s[1].getId.eraseMacroScopes
        let some o := os.find? (·.name == n) | Macro.throwErrorAt s[1] "no such oracle"
        `(SigabaNeo.DSL.Prog.close $(quote o.idx) $(← transStmts kind os rest))
      | ``sOracle => do
        let name := s[1].getId.eraseMacroScopes
        let args := s[2].getArgs
        let names : Array Term := args.map fun a => ⟨a[1]⟩
        let tys : Array Term := args.map fun a => ⟨a[3]⟩
        let argTy ← tupleType tys
        let o : OInfo := { name, idx := os.size, argTy }
        let memo := !s[3].isNone
        -- The body sees the logs of the earlier oracles and its own earlier queries.
        let body ← transBody (os.push o) (s[7].getSepArgs.toList.map (·[0]))
        -- `once`: a query after the first answered one is answered `[]`, unrecorded.
        let body ← if s[5].isNone then pure body else
          `(SigabaNeo.DSL.Body.log $(quote o.idx) fun sgbOwn =>
              if sgbOwn.isEmpty then $body else SigabaNeo.DSL.Body.invalid)
        let body ← match (if s[4].getNumArgs == 2 then some s[4] else none) with
          | some l => `(SigabaNeo.DSL.Body.log $(quote o.idx) fun sgbOwn =>
              SigabaNeo.DSL.Body.require (sgbOwn.length < $(⟨l[1]⟩)) $body)
          | none => pure body
        let pat ← tuplePat names
        let fn ← `(SigabaNeo.DSL.Body.args (β := $argTy) $(← lam (← `(($pat : $argTy))) body))
        let fn ← if names.size == 1 then
            `(SigabaNeo.DSL.Body.args (β := $argTy) fun ($(⟨names[0]!.raw⟩):ident : $argTy) => $body)
          else pure fn
        `(SigabaNeo.DSL.Prog.oracle $(quote memo) $fn $(← transStmts kind (os.push o) rest))
      | ``sSimulator => Macro.throwErrorAt s "`simulator` is the first statement of a requirement"
      | _ => Macro.throwErrorAt s "unknown statement"
    wrapLogsProg found t

/-- The statements of a script. -/
def scriptStmts (sc : Syntax) : Array Syntax := sc[0].getArgs.map (·[0])

end SigabaNeo.DSL.Surface
