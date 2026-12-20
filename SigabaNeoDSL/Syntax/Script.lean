import Lean
import SigabaNeoDSL.Vocab.Spec

/-!
# The script language (docs/DSL.md, §4)

Statements (`sgb_stmt`), oracle bodies (`sgb_block`), and their translation into `Prog`/`Body`
values. The translation is a direct transcription: one statement, one constructor (or one typed
helper of `SigabaNeoDSL.Vocab`).

| Statement | Translation |
| --- | --- |
| `p ← $ T` | `Drawable.prog (uniform T) fun p => …` |
| `p ← receive` | `Prog.recv fun p => …` |
| `p ← O e` (`O` a game oracle) | `Prog.ask i e fun p => …` (the challenger's query) |
| `p ← each (j : Fin m), O e` | `Prog.askEach i m (fun j => e) fun p => …` (`m` queries) |
| `p ← e` | `Drawable.prog e fun p => …` (a law or a call) |
| `let x := e` | `let x := e; …` |
| `var x : T := e` | `Prog.var (e : T) …` (game variable `i`) |
| `x := e`, `x a := e` | `Prog.assign i e …`, `Prog.assign i (x.set a e) …` |
| `send e` | `Prog.give e …` |
| `require P` | `Prog.require P …` |
| `return P` | `Prog.ret P` (last statement of an event game) |
| `oracle O (x : T) … [memo] [limit q] [once] := body` | `Prog.oracle memo (…) …` |
| `close O` | `Prog.close i …` |

An oracle body is a block of items separated by `;`: `p ← $ T`, `p ← e`, `let x := e`,
`require P`, `x := e`, `x a := e`, ending with the answer (a value, a law or a call), or with
`if c then block else block`, or with `match e with | pat => block …`.

In every statement after the declaration of a game oracle `O`, `O.queries`, `O.log` and `O.count`
read its log at that point (`Prog.log i fun l => …`); after the declaration of a game variable `x`,
`x` reads its current value (`Prog.readVar i fun x => …`).
-/

namespace SigabaNeo.DSL.Surface

open Lean

declare_syntax_cat sgb_stmt (behavior := both)
declare_syntax_cat sgb_bitem (behavior := both)
declare_syntax_cat sgb_block (behavior := both)

/-- A typed name: `x` (bits) or `x : T`. -/
syntax sgbVar := ident (" : " term)?
/-- A typed argument of a game oracle. -/
syntax sgbArgItem := ident " : " term
/-- Arguments of a game oracle: `(x : T)` or `(x : T, y : U)`. -/
syntax sgbArg := "(" sgbArgItem,+ ")"

/-- An item of an oracle body: a statement, or the final answer. -/
syntax sgbBodyItem := atomic(sgb_bitem) <|> term

/-- A block: items separated by `;`, the last one the answer. -/
syntax (name := block) sepBy1(sgbBodyItem, "; ") : sgb_block

syntax (name := bUniform) term:max " ← " "$ " term : sgb_bitem
syntax (name := bDraw) term:max " ← " term : sgb_bitem
syntax (name := bLet) "let " ident " := " term : sgb_bitem
syntax (name := bRequire) &"require " term : sgb_bitem
syntax (name := bAssign) ident (ppSpace term:max)? " := " term : sgb_bitem
syntax (name := bIf) "if " term " then " sgb_block " else " sgb_block : sgb_bitem
syntax (name := bMatch) "match " term " with" (ppLine " | " term " => " sgb_block)+ : sgb_bitem

syntax (name := sUniform) term:max " ← " "$ " term : sgb_stmt
syntax (name := sEach) term:max " ← " &"each " "(" ident " : " term ")" ", " term : sgb_stmt
syntax (name := sDraw) term:max " ← " term : sgb_stmt
syntax (name := sLet) "let " ident " := " term : sgb_stmt
syntax (name := sVar) &"var " ident " : " term " := " term : sgb_stmt
syntax (name := sAssign) ident (ppSpace term:max)? " := " term : sgb_stmt
syntax (name := sSend) &"send " term : sgb_stmt
syntax (name := sRequire) &"require " term : sgb_stmt
syntax (name := sReturn) "return " term : sgb_stmt
syntax (name := sClose) &"close " ident : sgb_stmt
syntax (name := sOracle) &"oracle " ident (ppSpace sgbArg)* (&" memo")? (&" limit " term:max)?
  (&" once")? " := " sgb_block : sgb_stmt

/-- A script: statements, one per line (or separated by `;`). -/
syntax sgbScript := many1Indent(sgb_stmt ";"?)

/-- The kind of game a script describes. -/
inductive Kind where
  /-- Ends with `return P`. -/
  | event
  /-- A distinguishing game: the adversary's final output is its guess. -/
  | dist
  deriving BEq

/-- A game oracle declared so far. -/
structure OInfo where
  name : Name
  idx : Nat
  argTy : Term
  /-- The type the challenger reads answers at (`Bits` unless declared). -/
  ansTy : Term

/-- A game variable declared so far. -/
structure VInfo where
  name : Name
  idx : Nat
  ty : Term

/-- What is in scope in a script: the game oracles and the game variables. -/
structure Scope where
  oracles : Array OInfo := #[]
  vars : Array VInfo := #[]

/-- The type of a typed name (`Bits` by default). -/
def varType (v : TSyntax ``sgbVar) : MacroM Term := do
  if v.raw[1].getNumArgs == 2 then return ⟨v.raw[1][1]⟩
  `(SigabaNeo.DSL.Bits)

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

/-- The log variable of game oracle `i`. -/
def logVar (i : Nat) : Ident := mkIdent (Name.mkSimple s!"sgbLog{i}")

/-- `stx` mentions the identifier `n`. -/
def mentions (stx : Syntax) (n : Name) : Bool :=
  (stx.find? fun s => s.isIdent && s.getId.eraseMacroScopes == n).isSome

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

/-- The game variables an item mentions. -/
def readVars (vs : Array VInfo) (stx : Syntax) : Array VInfo :=
  vs.filter fun v => mentions stx v.name

/-- Wrap `k` in reads of the logs and variables an item mentions (in a script). -/
def wrapProg (found : Array OInfo) (vs : Array VInfo) (k : Term) : MacroM Term := do
  let k ← vs.foldrM (fun v acc => do
    `(SigabaNeo.DSL.Prog.readVar (β := $v.ty) $(quote v.idx)
        fun $(mkIdent v.name):ident => $acc)) k
  found.foldrM (fun o acc => do
    `(SigabaNeo.DSL.Prog.log $(quote o.idx) fun $(logVar o.idx):ident => $acc)) k

/-- Wrap `k` in reads of the logs and variables an item mentions (in an oracle body). -/
def wrapBody (found : Array OInfo) (vs : Array VInfo) (k : Term) : MacroM Term := do
  let k ← vs.foldrM (fun v acc => do
    `(SigabaNeo.DSL.Body.readVar (β := $v.ty) $(quote v.idx)
        fun $(mkIdent v.name):ident => $acc)) k
  found.foldrM (fun o acc => do
    `(SigabaNeo.DSL.Body.log $(quote o.idx) fun $(logVar o.idx):ident => $acc)) k

/-- The game variable assigned by `x := e` or `x a := e`, and the value assigned. -/
def assignValue (sc : Scope) (x : Syntax) (arg : Syntax) (e : Syntax) :
    MacroM (VInfo × Term) := do
  let n := x.getId.eraseMacroScopes
  let some v := sc.vars.find? (·.name == n) | Macro.throwErrorAt x "not a game variable"
  if arg.isNone then return (v, ⟨e⟩)
  return (v, ← `(SigabaNeo.DSL.PartialMap.set $(mkIdent n) $(⟨arg[0]⟩) $(⟨e⟩)))

mutual

/-- An oracle body: a block. -/
partial def transBlock (sc : Scope) (blk : Syntax) : MacroM Term := do
  unless blk.getKind == ``block do Macro.throwErrorAt blk "expected a block"
  transBody sc (blk[0].getSepArgs.toList.map (·[0]))

/-- The items of an oracle body. -/
partial def transBody (sc : Scope) (items : List Syntax) : MacroM Term := do
  match items with
  | [] => Macro.throwError "an oracle body ends with its answer"
  | [it] =>
    let (it, found) ← readLogs sc.oracles it
    let vs := readVars sc.vars it
    let t ← match it.getKind with
      | ``bIf => do
        let thn ← transBlock sc it[3]
        let els ← transBlock sc it[5]
        `(if $(⟨it[1]⟩) then $thn else $els)
      | ``bMatch => do
        let alts ← it[3].getArgs.mapM fun a => do
          `(Lean.Parser.Term.matchAltExpr| | $(⟨a[1]⟩):term => $(← transBlock sc a[3]))
        `(match $(⟨it[1]⟩):term with $alts:matchAlt*)
      | k =>
        if it.getKind == choiceKind || k.toString.startsWith "SigabaNeo.DSL.Surface.b" then
          Macro.throwErrorAt it "an oracle body ends with its answer (a term, `if` or `match`)"
        `(SigabaNeo.DSL.Answerable.answer $(⟨it⟩))
    wrapBody found vs t
  | it :: rest =>
    let (it, found) ← readLogs sc.oracles it
    let vs := readVars sc.vars it
    let k ← transBody sc rest
    let t ← match it.getKind with
      | ``bUniform => do
        let src ← `(SigabaNeo.DSL.uniform $(⟨it[3]⟩))
        `(SigabaNeo.DSL.Drawable.body $src $(← lamFrom src ⟨it[0]⟩ k))
      | ``bDraw => do `(SigabaNeo.DSL.Drawable.body $(⟨it[2]⟩) $(← lamFrom ⟨it[2]⟩ ⟨it[0]⟩ k))
      | ``bLet => do `(let $(⟨it[1]⟩):ident := $(⟨it[3]⟩); $k)
      | ``bRequire => do `(SigabaNeo.DSL.Body.require $(⟨it[1]⟩) $k)
      | ``bAssign => do
        let (v, e) ← assignValue sc it[0] it[1] it[3]
        `(SigabaNeo.DSL.Body.assign (β := $v.ty) $(quote v.idx) $e $k)
      | _ => Macro.throwErrorAt it "only the last item of an oracle body is its answer"
    wrapBody found vs t

end

/-- `O e₁ … eₖ` with `O` one of `os`: the oracle and its argument (`e₁` or the tuple). -/
def oracleCall? (os : Array OInfo) (t : Syntax) : MacroM (Option (OInfo × Term)) := do
  let (head, args) :=
    if t.getKind == ``Lean.Parser.Term.app then (t[0], t[1].getArgs) else (t, #[])
  unless head.isIdent do return none
  let some o := os.find? (·.name == head.getId.eraseMacroScopes) | return none
  let arg : Term ← match args.size with
    | 0 => `(())
    | 1 => pure ⟨args[0]!⟩
    | _ => tuplePat (args.map (⟨·⟩))
  return some (o, arg)

/-- `Fin m` → `m`. -/
def finSize (t : Syntax) : MacroM Term := do
  match (⟨t⟩ : Term) with
  | `(Fin $m) => pure m
  | _ => Macro.throwErrorAt t "`each` ranges over `Fin m`"

/-- The number of game oracles a script declares. -/
def countOracles (ss : Array Syntax) : Nat := (ss.filter (·.getKind == ``sOracle)).size

/-- The kind of a script: an event game if it ends with `return`. -/
def scriptKind (ss : Array Syntax) : Kind :=
  if ss.any (·.getKind == ``sReturn) then .event else .dist

/-- A script, as a `Prog` term. -/
partial def transStmts (kind : Kind) (sc : Scope) (ss : List Syntax) : MacroM Term := do
  match ss with
  | [] =>
    if kind == .dist then `(SigabaNeo.DSL.Prog.done ())
    else Macro.throwError "an event game ends with `return …`"
  | s :: rest =>
    let (s, found) ← readLogs sc.oracles s
    let vs := match s.getKind with
      | ``sVar => readVars sc.vars s[5]
      | _ => readVars sc.vars s
    let t ← match s.getKind with
      | ``sUniform => do
        let src ← `(SigabaNeo.DSL.uniform $(⟨s[3]⟩))
        `(SigabaNeo.DSL.Drawable.prog $src $(← lamFrom src ⟨s[0]⟩ (← transStmts kind sc rest)))
      | ``sDraw => do
        let rhs := s[2]
        if rhs.isIdent && rhs.getId.eraseMacroScopes == `receive then
          `(SigabaNeo.DSL.Prog.recv $(← lam ⟨s[0]⟩ (← transStmts kind sc rest)))
        else if let some (o, arg) ← oracleCall? sc.oracles rhs then
          `(SigabaNeo.DSL.Prog.ask (β := $o.argTy) (γ := $o.ansTy) $(quote o.idx) $arg
            $(← lam ⟨s[0]⟩ (← transStmts kind sc rest)))
        else
          `(SigabaNeo.DSL.Drawable.prog $(⟨rhs⟩)
            $(← lamFrom ⟨rhs⟩ ⟨s[0]⟩ (← transStmts kind sc rest)))
      | ``sLet => do `(let $(⟨s[1]⟩):ident := $(⟨s[3]⟩); $(← transStmts kind sc rest))
      | ``sVar => do
        let v : VInfo := { name := s[1].getId.eraseMacroScopes, idx := sc.vars.size, ty := ⟨s[3]⟩ }
        `(SigabaNeo.DSL.Prog.var ($(⟨s[5]⟩) : $v.ty)
            $(← transStmts kind { sc with vars := sc.vars.push v } rest))
      | ``sAssign => do
        let (v, e) ← assignValue sc s[0] s[1] s[3]
        `(SigabaNeo.DSL.Prog.assign (β := $v.ty) $(quote v.idx) $e $(← transStmts kind sc rest))
      | ``sSend => do `(SigabaNeo.DSL.Prog.give $(⟨s[1]⟩) $(← transStmts kind sc rest))
      | ``sRequire => do `(SigabaNeo.DSL.Prog.require $(⟨s[1]⟩) $(← transStmts kind sc rest))
      | ``sReturn => do
        unless rest.isEmpty do Macro.throwErrorAt s "`return` ends the script"
        unless kind == .event do Macro.throwErrorAt s "`return` ends an event game"
        `(SigabaNeo.DSL.Prog.ret $(⟨s[1]⟩))
      | ``sClose => do
        let n := s[1].getId.eraseMacroScopes
        let some o := sc.oracles.find? (·.name == n) | Macro.throwErrorAt s[1] "no such oracle"
        `(SigabaNeo.DSL.Prog.close $(quote o.idx) $(← transStmts kind sc rest))
      | ``sOracle => do
        let name := s[1].getId.eraseMacroScopes
        let args := s[2].getArgs.flatMap fun a => a[1].getSepArgs
        let names : Array Term := args.map fun a => ⟨a[0]⟩
        let tys : Array Term := args.map fun a => ⟨a[2]⟩
        let argTy ← tupleType tys
        let o : OInfo := { name, idx := sc.oracles.size, argTy, ansTy := ← `(SigabaNeo.DSL.Bits) }
        let memo := !s[3].isNone
        let sc' := { sc with oracles := sc.oracles.push o }
        -- The body sees the logs of the earlier oracles and its own earlier queries.
        let body ← transBlock sc' s[7]
        -- `once`: a query after the first answered one is answered `[]`, unrecorded.
        let body ← if s[5].isNone then pure body else
          `(SigabaNeo.DSL.Body.log $(quote o.idx) fun sgbOwn =>
              if sgbOwn.isEmpty then $body else SigabaNeo.DSL.Body.invalid)
        let body ← match (if s[4].getNumArgs == 2 then some s[4] else none) with
          | some l => `(SigabaNeo.DSL.Body.log $(quote o.idx) fun sgbOwn =>
              SigabaNeo.DSL.Body.require (sgbOwn.length < $(⟨l[1]⟩)) $body)
          | none => pure body
        let pat ← tuplePat names
        let fn ← if names.size == 1 then
            `(SigabaNeo.DSL.Body.args (β := $argTy) fun ($(⟨names[0]!.raw⟩):ident : $argTy) => $body)
          else
            `(SigabaNeo.DSL.Body.args (β := $argTy) $(← lam (← `(($pat : $argTy))) body))
        `(SigabaNeo.DSL.Prog.oracle $(quote memo) $fn $(← transStmts kind sc' rest))
      | ``sEach => do
        let some (o, arg) ← oracleCall? sc.oracles s[9]
          | Macro.throwErrorAt s[9] "`each` queries a declared game oracle"
        let m ← finSize s[6]
        let j : Ident := ⟨s[4]⟩
        `(SigabaNeo.DSL.Prog.askEach (β := $o.argTy) (γ := $o.ansTy) $(quote o.idx) $m
            (fun ($j : Fin $m) => $arg) $(← lam ⟨s[0]⟩ (← transStmts kind sc rest)))
      | _ => Macro.throwErrorAt s "unknown statement"
    wrapProg found vs t

/-- The statements of a script. -/
def scriptStmts (sc : Syntax) : Array Syntax := sc[0].getArgs.map (·[0])

end SigabaNeo.DSL.Surface
