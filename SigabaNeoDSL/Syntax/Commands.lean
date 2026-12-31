import SigabaNeoDSL.Syntax.StatefulOracle
import SigabaNeoDSL.Syntax.Size
import SigabaNeoDSL.Vocab.Spec
import SigabaNeoDSL.Vocab.NandCosts
import SigabaNeoDSL.Wiring
import SigabaNeo.Trusted.Check
import Mathlib.Data.Fin.VecNotation

/-!
# The commands (docs/DSL.md)

Each command expands to ordinary declarations whose values are the `SigabaNeoDSL.Vocab` data;
`#sigaba_show X` prints the block that defined `X`.

The five declaration headers have no parameters. Reusable primitives, assumptions
and oracles may declare named `slots` in the body. Only the problem selects their
values. A primitive's `types` and requirement fields may additionally be left as
holes for a submission. The generated Lean definitions expose the slot values to
proofs in declaration order.

**`sigaba primitive X where …`** declares `X.Alg`, `X.sig`, `X.Req` and a primitive
builder. Inside the block the security parameter is `κ`. A type slot `A` stands for
`A κ` and a function-class slot `F` for the descriptions `(F κ).Desc`.

**`sigaba assumption X where …`** specifies a decision or search game, or a
specialization of an existing game. Its strength is chosen by the problem.

**`sigaba oracle O where …`** specifies the public and private operations,
query prices and properties of an oracle. If it gives algorithm bodies, it also
declares `O.model` with the initial law and state transition for the selected settings.

**`sigaba problem X : P where …`** fills the settings, names the allowed
assumptions and oracles and declares the remaining holes of `P`. It produces
`X`, `X.assumptions` and `X.registry`.

**`sigaba submission U : X where …`** fills every remaining hole, gives the
implementation circuit and declares the submission `U.data` and the closed theorem
`U : U.target`. The target includes the generic rules of the circuit, determinism where
the primitive asks for it, every requirement and initial premise validity. The mandatory
per-algorithm `costs` blocks yield `U.costs` for the same physical networks.
-/

namespace SigabaNeo.DSL

/-- Restrict direct adversary access when a game mediates an oracle. Its `isPublic` mask,
implementation law, and query charges are unchanged. Require a witness for the configured
oracle so the universal quantifier over implementations cannot hold vacuously. -/
def mediated (O : Oracle) (_existsImpl : ∃ I, O.Holds I) : Oracle :=
  { O with advDirect := fun _ ↦ false }

/-- The statement a submission proves. -/
abbrev Spec {P : Primitive} {R : Registry} (u : Submission P R) : Prop := SigabaNeo.Spec P R u

/-- One proof field per requirement. Each field sees exactly its own premises. -/
abbrev Proves {P : Primitive} {R : Registry} (u : Submission P R) (i : P.PropIndex) : Prop :=
  ∀ h : u.Deterministic, (∀ d ∈ u.deps i, d.Holds) → ∀ I, u.oracle.Holds I →
    P.prop i u.oracle (u.impl h) I

/-- The target from its parts. -/
theorem spec_of {P : Primitive} {R : Registry} {u : Submission P R} (hv : u.circuit.Valid) (hm : u.Matches)
    (hc : u.Realized) (hd : u.Deterministic) (hr : ∀ i, Proves u i) : SigabaNeo.Spec P R u :=
  ⟨⟨hv, hm, hc⟩, hd, fun i => hr i hd⟩

/-- The short form of a premise takes a snapshot of the problem's initial strength. -/
theorem initial_valid (t : Size .bound) : t.covers Subst.identity t := by
  refine Or.inr ⟨by simp [Subst.identity], Or.inr ⟨by simp [Subst.identity], ?_⟩⟩
  exact (Size.coeffLe_iff t _ _ t.c_pos).mpr (by simp [Size.substCoeff, Subst.identity])

end SigabaNeo.DSL

namespace SigabaNeo.DSL.Surface

open Lean Elab Command

/-- `c returns v`: the deterministic call `c` returns `v`. -/
syntax:50 term:51 " returns " term:51 : term
macro_rules | `($c returns $v) => `(SigabaNeo.DSL.Call.Returns $c $v)

/-- The alternative of a choice node of one of the given kinds (or the node itself). -/
def unchoice (kinds : Array SyntaxNodeKind) (s : Syntax) : Syntax :=
  if s.getKind == choiceKind then
    (s.getArgs.find? fun a => kinds.contains a.getKind).getD s[0]
  else s

/-- A name written `R.a` as one atomic name `«R.a»`. -/
def flatName (n : Name) : Name := Name.mkSimple (n.eraseMacroScopes.toString (escape := false))

/-! ### Claims -/

declare_syntax_cat sgb_claim (behavior := both)
syntax (name := cExists) "∃ " ident (&" within " term)? ", " sgb_claim : sgb_claim
syntax (name := cPr) &"Pr" "[" term "]" " ≤ " term : sgb_claim
syntax (name := cAdvLe) &"Adv" "[" term "]" " ≤ " term : sgb_claim
syntax (name := cAdvEq) &"Adv" "[" term "]" " = " num : sgb_claim
syntax (name := cSearch) &"SearchHard " term:max " at " term : sgb_claim
syntax (name := cDecision) &"DecisionHard " term:max " at " term : sgb_claim
syntax (name := cCostPr) &"cost" " ≳ " term:max " · " &"Pr" "[" term "]" : sgb_claim
syntax (name := cCostAdv) &"cost" " ≳ " term:max " · " &"Adv" "[" term "]" "²" : sgb_claim
syntax (name := cProp) (priority := low) term : sgb_claim

/-- The claim kinds, preferred over a plain proposition. -/
def claimKinds : Array SyntaxNodeKind :=
  #[``cExists, ``cPr, ``cAdvLe, ``cAdvEq, ``cSearch, ``cDecision, ``cCostPr, ``cCostAdv]

/-! ### Blocks -/

/-- Configuration slots are declared in the body, never on a command header. -/
syntax sgbSlots := &"slots" many1Indent(ident " : " term)

/-- The setting names in a block with an optional `slots` section. -/
def slotRows (stx : Syntax) : Array Syntax :=
  if let some rows := stx[5].getOptional? then rows[1].getArgs else #[]

/-- Ordinary Lean binders behind a reusable template. The DSL only exposes named settings. -/
def settingBinders (stx : Syntax) : MacroM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) :=
  (slotRows stx).mapM fun r => `(bracketedBinder| ($(⟨r[0]⟩):ident : $(⟨r[2]⟩)))

/-- A row of an algorithm table. -/
syntax sgbAlg := ident "(" sgbVar,* ")" " → " "(" sgbVar,* ")" (&" randomized")?

/-- The signature of a machine argument of a game. -/
syntax sgbMachSig := "(" sgbVar,* ")" " → " "(" sgbVar,* ")"
/-- A machine argument of a game: `(Sim : (x : T) → (y : U))`. -/
syntax sgbMachArg := "(" ident " : " sgbMachSig ")"
/-- An argument of a game: a machine or a value. -/
syntax sgbGameArg := atomic(sgbMachArg) <|> bracketedBinder

declare_syntax_cat sgb_type (behavior := both)
syntax (name := tClass) ident " ⊆ " term:max " → " term : sgb_type
syntax (name := tFixed) ident " := " term : sgb_type
syntax (name := tSlots) ident (ppSpace colGt ident)* : sgb_type

declare_syntax_cat sgb_item (behavior := both)
syntax (name := iTypes) &"types" many1Indent(sgb_type) : sgb_item
syntax (name := iGiven) &"given " term : sgb_item
/-- `vocabulary 1`: the vocabulary version (docs/CIRCUIT.md). -/
syntax (name := iVocab) &"vocabulary " num : sgb_item
syntax (name := iAlgs) &"algorithms" many1Indent(sgbAlg) : sgb_item
syntax (name := iDef) "def " ident (ppSpace Lean.Parser.Term.funBinder)* " := " term : sgb_item
syntax (name := iGame) &"game " ident (ppSpace sgbGameArg)* " := " sgbScript : sgb_item
syntax (name := iReq) &"requirement " ident (ppSpace bracketedBinder)* " := " sgb_claim :
  sgb_item

/-- `sigaba primitive X where items`. -/
syntax (name := sgbPrimitive) (docComment)? "sigaba " &"primitive " ident " where" (sgbSlots)?
  many1Indent(sgb_item) : command

/-- A slot of a primitive. -/
inductive SlotKind where
  | type
  | cls (dom cod : Term)
  | fixed (t : Term)

/-- An algorithm row. -/
structure AlgRow where
  name : Ident
  ins : Array (TSyntax ``sgbVar)
  outs : Array (TSyntax ``sgbVar)
  random : Bool

/-- A game: its name, its number of game oracles, its kind and its definition. -/
structure GInfo where
  name : Name
  oracles : Nat
  kind : Kind
  defn : Term

/-- The ident `κ`. -/
def kappa : Ident := mkIdent `κ

/-- Replace the slots by their values at `κ`. -/
def substSlots (slots : Array (Name × SlotKind)) (stx : Syntax) : MacroM Syntax :=
  stx.replaceM fun s => do
    if s.isIdent then
      let n := s.getId.eraseMacroScopes
      if let some (_, k) := slots.find? (·.1 == n) then
        let x := mkIdent n
        match k with
        | .type => return some (← `(($x $kappa))).raw
        | .cls _ _ => return some (← `((($x $kappa)).Desc)).raw
        | .fixed t => return some (← `(($t))).raw
    return none

/-- The type of an algorithm's outputs. -/
def outType (outs : Array (TSyntax ``sgbVar)) : MacroM Term := do
  tupleType (← outs.mapM varType)

/-- An enumeration with `DecidableEq` and `Fintype`. -/
def enumDecls (T : Ident) (cs : Array Ident) : MacroM (Array Syntax) := do
  let ctors ← cs.mapM fun c => do
    let c := mkIdent c.getId.eraseMacroScopes
    `(Lean.Parser.Command.ctor| | $c:ident)
  let full : Array Term := cs.map fun c => mkIdent (T.getId ++ c.getId.eraseMacroScopes)
  let inst := mkIdent (T.getId ++ `instFintype)
  return #[← `(command| inductive $T:ident where $ctors:ctor* deriving DecidableEq),
    ← `(command| instance $inst:ident : Fintype $T :=
          ⟨⟨Multiset.ofList [$full,*], by decide⟩, by intro x; cases x <;> decide⟩)]

/-- `fun x₁ … xₖ => call [bits x₁, …, bits xₖ]` with its type `T₁ → … → Call outs`. -/
def callFn (ins : Array (TSyntax ``sgbVar)) (outs : Term) (mk : Term → MacroM Term) :
    MacroM (Term × Term) := do
  let xs := ins.map varName
  let tys ← ins.mapM varType
  let enc ← xs.mapM fun x => `(SigabaNeo.DSL.bits $x)
  let ty ← tys.foldrM (fun t acc => `($t → $acc)) (← `(SigabaNeo.DSL.Call $outs))
  let call ← mk (← `([$enc,*]))
  let fn ← if xs.isEmpty then pure call else `(fun $(xs.map (⟨·.raw⟩))* => $call)
  return (ty, fn)

/-- The binders `(x : T)` of a bracketed binder, as `fun` binders. -/
def funBinders (b : Syntax) : MacroM (Array (TSyntax ``Lean.Parser.Term.funBinder)) := do
  match (⟨b⟩ : TSyntax ``Lean.Parser.Term.bracketedBinder) with
  | `(bracketedBinder| ($xs:ident* : $T)) => xs.mapM fun x => `(Lean.Parser.Term.funBinder| ($x : $T))
  | `(bracketedBinder| {$xs:ident* : $T}) => xs.mapM fun x => `(Lean.Parser.Term.funBinder| {$x : $T})
  | `(bracketedBinder| [$x:ident : $T]) => return #[← `(Lean.Parser.Term.funBinder| [$x : $T])]
  | `(bracketedBinder| [$T]) => return #[← `(Lean.Parser.Term.funBinder| [$T])]
  | _ => Macro.throwErrorAt b "unsupported binder"

/-- What claims need to know about the block they are in. -/
structure ClaimCtx where
  /-- `scope exs body`: `body` at `κ`, under the local definitions, with the existential machines
  `exs` taken at `κ`. -/
  scope : Array Ident → Term → MacroM Term
  /-- The games. -/
  games : Array GInfo
  /-- `fun κ => Ext`. -/
  ext : Term
  /-- The number of adversary channels to the oracles. -/
  advOps : Term
  /-- The cost of an adversary's queries, `fun κ q => …`. -/
  advCost : Term
  /-- The adversary's input, `fun κ => …`. -/
  input : Term
  /-- The number of channels of existentially quantified machines. -/
  progOps : Term
  /-- The cost of their queries, `fun κ q => …`. -/
  progCost : Term
  /-- True for oracle properties, whose statistical claims quantify over every strategy. -/
  strategies : Bool

/-- The game a claim speaks about (the first declared game its term mentions). -/
def gameOf (cx : ClaimCtx) (g : Syntax) : MacroM GInfo := do
  match cx.games.find? fun gi => mentions g gi.name with
  | some gi => pure gi
  | none => Macro.throwErrorAt g "a claim speaks about a game declared by `game`"

/-- The number of channels of an adversary of a game. -/
def opsOf (cx : ClaimCtx) (gi : GInfo) : MacroM Term :=
  `(1 + $cx.advOps + $(quote gi.oracles))

/-- A claim, as a proposition. -/
partial def transClaim (cx : ClaimCtx) (exs : Array Ident) (c : Syntax) : MacroM Term := do
  let c := unchoice claimKinds c
  let κ := kappa
  let atK (body : Term) : MacroM Term := cx.scope exs body
  match c.getKind with
  | ``cExists => do
    let M : Ident := ⟨c[1]⟩
    let inner ← transClaim cx (exs.push M) c[4]
    if c[2].isNone then
      `(∃ $M:ident : ℕ → SigabaNeo.Program $cx.progOps, $inner)
    else
      `(∃ $M:ident : ℕ → SigabaNeo.Program $cx.progOps,
          SigabaNeo.DSL.WithinCost $M $cx.progCost $(⟨c[2][1]⟩) ∧ $inner)
  | ``cPr => do
    let g : Term := ⟨c[2]⟩
    let gi ← gameOf cx g
    let ops ← opsOf cx gi
    match (⟨c[5]⟩ : Term) with
    | `(1 / $t) =>
      if cx.strategies then Macro.throwErrorAt c "a property states `Pr[G] ≤ ε`"
      `(SigabaNeo.DSL.PrLeInv $ops (fun $κ:ident => $(← atK g)) $cx.input $cx.ext $t)
    | e =>
      let form := if cx.strategies then mkIdent ``SigabaNeo.DSL.PrLeAll
        else mkIdent ``SigabaNeo.DSL.PrLe
      `(∀ $κ:ident : ℕ, $(← atK (← `($form $ops $g ($cx.input $κ) ($cx.ext $κ) $e))))
  | ``cAdvLe | ``cAdvEq => do
    let g : Term := ⟨c[2]⟩
    let gi ← gameOf cx g
    let ops ← opsOf cx gi
    let e : Term ← if c.getKind == ``cAdvLe then pure ⟨c[5]⟩ else do
      unless c[5].isNatLit? == some 0 do Macro.throwErrorAt c[5] "expected `Adv[G] = 0`"
      `(0)
    let form := if cx.strategies then mkIdent ``SigabaNeo.DSL.AdvLeAll
      else mkIdent ``SigabaNeo.DSL.AdvLe
    `(∀ $κ:ident : ℕ, $(← atK (← `($form $ops $g ($cx.input $κ) ($cx.ext $κ) $e))))
  | ``cSearch | ``cDecision | ``cCostPr | ``cCostAdv => do
    let (g, t, search) : Term × Term × Bool := match c.getKind with
      | ``cSearch => (⟨c[1]⟩, ⟨c[3]⟩, true)
      | ``cDecision => (⟨c[1]⟩, ⟨c[3]⟩, false)
      | ``cCostPr => (⟨c[6]⟩, ⟨c[2]⟩, true)
      | _ => (⟨c[6]⟩, ⟨c[2]⟩, false)
    if cx.strategies && search then
      Macro.throwErrorAt c "oracle properties do not support SearchHard"
    let gi ← gameOf cx g
    let ops ← opsOf cx gi
    let form := if search then mkIdent ``SigabaNeo.DSL.SearchHard
      else mkIdent ``SigabaNeo.DSL.DecisionHard
    `($form $ops $cx.advCost (fun $κ:ident => $(← atK g)) $cx.input $cx.ext $t)
  | _ => do `(∀ $κ:ident : ℕ, $(← atK ⟨c[0]⟩))

/-- The local definition of a game, as a function of its arguments; a machine argument becomes a
`Machine progOps` with a local call function of the same name. -/
def gameDefn (slots : Array (Name × SlotKind)) (progOps : Term) (g : Syntax) : MacroM GInfo := do
  let name := g[1].getId.eraseMacroScopes
  let ss ← (scriptStmts g[4]).mapM (substSlots slots)
  let kind := scriptKind ss
  let body ← transStmts kind {} ss.toList
  let mut binders : Array (TSyntax ``Lean.Parser.Term.funBinder) := #[]
  let mut calls : Array (Ident × Term × Term) := #[]
  for a in g[2].getArgs do
    let inner := a[0]
    if inner.getKind == ``sgbMachArg then
      let M : Ident := ⟨inner[1]⟩
      let sig := inner[3]
      let ins : Array (TSyntax ``sgbVar) ← sig[1].getSepArgs.mapM fun v => do
        pure ⟨← substSlots slots v⟩
      let outs : Array (TSyntax ``sgbVar) ← sig[5].getSepArgs.mapM fun v => do
        pure ⟨← substSlots slots v⟩
      binders := binders.push (← `(Lean.Parser.Term.funBinder| ($M : SigabaNeo.Program $progOps)))
      let (ty, fn) ← callFn ins (← outType outs) fun enc =>
        `(SigabaNeo.DSL.Call.ofProgram $M sgbPw $enc)
      calls := calls.push (M, ty, fn)
    else
      binders := binders ++ (← funBinders (← substSlots slots inner))
  let body ← calls.foldrM (fun (M, ty, fn) acc => `(let $M:ident : $ty := $fn; $acc)) body
  let defn ← if binders.isEmpty then pure body else `(fun $binders* => $body)
  return { name, oracles := countOracles ss, kind, defn }

/-- `let M := M κ` for each existential machine. -/
def shadowExs (exs : Array Ident) (k : Term) : MacroM Term :=
  exs.foldrM (fun M acc => `(let $M:ident := $M $kappa; $acc)) k

/-- Wrap `k` in the games it mentions and the local definitions. -/
def wrapLocals (games : Array GInfo) (defs : Array Syntax) (k : Term) : MacroM Term := do
  let mut k := k
  for gi in games.reverse do
    if mentions k gi.name then
      k ← `(let $(mkIdent gi.name):ident := $gi.defn; $k)
  for d in defs.reverse do
    let bs : Array (TSyntax ``Lean.Parser.Term.funBinder) := d[2].getArgs.map (⟨·⟩)
    k ← if bs.isEmpty then `(let $(⟨d[1]⟩):ident := $(⟨d[4]⟩); $k)
      else `(let $(⟨d[1]⟩):ident := fun $bs* => $(⟨d[4]⟩); $k)
  return k

/-- The `given` tuple as one word. -/
def givenWord (g0 : Term) : MacroM Term := do
  match g0 with
  | `(($a, $bs,*)) =>
    let ws ← (#[a] ++ bs.getElems).mapM fun t => `(SigabaNeo.DSL.bits $t)
    `((SigabaNeo.encodeTuple [$ws,*] : SigabaNeo.DSL.Bits))
  | _ => `(SigabaNeo.DSL.bits $g0)

/-- Expand a `sigaba primitive` block. -/
def expandPrimitive (stx : Syntax) : MacroM Syntax := do
  let doc? : Option (TSyntax ``Lean.Parser.Command.docComment) := stx[0].getOptional?.map (⟨·⟩)
  let X : Ident := ⟨stx[3]⟩
  let binders ← settingBinders stx
  let items := stx[6].getArgs
  let mk (s : String) : Ident := mkIdent (X.getId ++ Name.mkSimple s)
  let κ := kappa
  let mut slots : Array (Name × SlotKind) := #[]
  let mut given? : Option Term := none
  let mut vocab : TSyntax `term ← `(1)
  let mut rows : Array AlgRow := #[]
  let mut defs : Array Syntax := #[]
  let mut gameStx : Array Syntax := #[]
  let mut reqs : Array Syntax := #[]
  for it in items do
    match it.getKind with
    | ``iTypes =>
      for t in it[1].getArgs do
        match t.getKind with
        | ``tSlots =>
          for x in #[t[0]] ++ t[1].getArgs do slots := slots.push (x.getId.eraseMacroScopes, .type)
        | ``tClass => slots := slots.push (t[0].getId.eraseMacroScopes, .cls ⟨t[2]⟩ ⟨t[4]⟩)
        | _ => slots := slots.push (t[0].getId.eraseMacroScopes, .fixed ⟨t[2]⟩)
    | ``iGiven => given? := some ⟨it[1]⟩
    | ``iVocab =>
      vocab := ⟨it[1]⟩
    | ``iAlgs =>
      for r in it[1].getArgs do
        rows := rows.push ⟨⟨r[0]⟩, r[2].getSepArgs.map (⟨·⟩), r[6].getSepArgs.map (⟨·⟩),
          !r[8].isNone⟩
    | ``iDef => defs := defs.push it
    | ``iGame => gameStx := gameStx.push it
    | ``iReq => reqs := reqs.push it
    | _ => Macro.throwErrorAt it "unknown item"
  for row in slotRows stx do
    let name := row[0].getId.eraseMacroScopes
    if slots.any (·.1 == name) then
      Macro.throwErrorAt row[0] "`{name}` occurs in both `slots` and `types`"
  let some given := given? | Macro.throwErrorAt stx "a primitive needs `given (…)`"
  if rows.isEmpty then Macro.throwErrorAt stx "a primitive needs `algorithms`"
  let given : Term := ⟨← substSlots slots (← givenWord given)⟩
  rows ← rows.mapM fun r => do
    pure { r with ins := ← r.ins.mapM fun v => do pure ⟨← substSlots slots v⟩,
                  outs := ← r.outs.mapM fun v => do pure ⟨← substSlots slots v⟩ }
  defs ← defs.mapM (substSlots slots)
  let algT := mk "Alg"
  let sigN := mk "sig"
  let reqT := mk "Req"
  let ctor (T : Ident) (c : Ident) : Ident := mkIdent (T.getId ++ c.getId.eraseMacroScopes)
  let algDecls ← enumDecls algT (rows.map (·.name))
  let sigAlts ← rows.mapM fun r => do
    let ins : Array Term := r.ins.map fun v => quote (varName v).getId.eraseMacroScopes.toString
    let outs : Array Term := r.outs.map fun v => quote (varName v).getId.eraseMacroScopes.toString
    `(Lean.Parser.Term.matchAltExpr| | $(ctor algT r.name):ident =>
        { name := $(quote r.name.getId.eraseMacroScopes.toString), inputs := [$ins,*],
          outputs := [$outs,*], randomized := $(quote r.random) })
  let sigDecl ← `(command| def $sigN:ident : $algT → SigabaNeo.AlgSig $sigAlts:matchAlt*)
  let reqDecls ← enumDecls reqT (reqs.map fun r => ⟨r[1]⟩)
  let O := mkIdent `sgbO
  let implF := mkIdent `sgbImpl
  let I := mkIdent `sgbI
  let progOps ← `((SigabaNeo.Oracle.ops $O))
  let games ← gameStx.mapM (gameDefn slots progOps)
  let scope (exs : Array Ident) (body : Term) : MacroM Term := do
    let mut k ← wrapLocals games defs (← shadowExs exs body)
    for r in rows.reverse do
      let (ty, fn) ← callFn r.ins (← outType r.outs) fun enc =>
        `(SigabaNeo.DSL.Call.ofImpl ($implF $κ) $(ctor algT r.name) sgbPw $enc)
      k ← `(let $(r.name):ident : $ty := $fn; $k)
    `(let sgbPw : SigabaNeo.DSL.Bits := $given; $k)
  let cx : ClaimCtx := {
    scope, games
    ext := ← `(fun $κ:ident => SigabaNeo.DSL.Ext.of $O ($I $κ))
    advOps := ← `((SigabaNeo.Oracle.ops $O))
    advCost := ← `(fun $κ:ident => SigabaNeo.DSL.Ext.advCost $O $κ)
    input := ← `(fun $κ:ident => $given)
    progOps
    progCost := ← `(fun $κ:ident => SigabaNeo.Oracle.queryCost $O $κ)
    strategies := false }
  -- Requirement arguments `(a : T)` become the primitive's arguments `«R.a»`.
  let mut argBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
  let mut reqAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for r in reqs do
    let rn := r[1].getId.eraseMacroScopes
    let mut prop ← transClaim cx #[] (← substSlots slots r[4])
    let mut lets : Array (Ident × Ident) := #[]
    for b in r[2].getArgs do
      match (⟨b⟩ : TSyntax ``Lean.Parser.Term.bracketedBinder) with
      | `(bracketedBinder| ($xs:ident* : $T)) =>
        let T : Term := ⟨← substSlots slots T⟩
        for x in xs do
          let full := mkIdent (Name.mkSimple s!"{rn}.{x.getId.eraseMacroScopes}")
          argBinders := argBinders.push (← `(bracketedBinder| ($full : $T)))
          lets := lets.push (x, full)
      | _ => Macro.throwErrorAt b "a requirement argument is `(a : T)`"
    for (x, full) in lets.reverse do
      prop ← `(let $x:ident := $full; $prop)
    reqAlts := reqAlts.push (← `(Lean.Parser.Term.matchAltExpr| | $(ctor reqT ⟨r[1]⟩):ident => $prop))
  let mut slotBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
  for (n, k) in slots do
    let x := mkIdent n
    match k with
    | .type =>
      slotBinders := slotBinders.push (← `(bracketedBinder| ($x : ℕ → Type)))
      slotBinders := slotBinders.push
        (← `(bracketedBinder| [∀ $κ:ident, SigabaNeo.DSL.HasBits ($x $κ)]))
    | .cls dom cod =>
      let dom : Term := ⟨← substSlots slots dom⟩
      let cod : Term := ⟨← substSlots slots cod⟩
      slotBinders := slotBinders.push
        (← `(bracketedBinder| ($x : ($κ : ℕ) → SigabaNeo.DSL.FunctionClass $dom $cod)))
    | .fixed _ => pure ()
  let bs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) :=
    binders ++ slotBinders ++ argBinders
  let req ← if reqAlts.isEmpty then `(fun r => nomatch r) else
    `(fun r => match r with $reqAlts:matchAlt*)
  let primDecl ← `(command|
    set_option linter.unusedVariables false in
    $[$doc?:docComment]? noncomputable def $X:ident $bs:bracketedBinder*
        (sgbOracles : List SigabaNeo.Oracle) : SigabaNeo.Primitive :=
      SigabaNeo.DSL.PrimitiveSpec.toPrimitive
        { Alg := $algT, sig := $sigN, given := fun $κ:ident => $given, Req := $reqT,
          oracles := sgbOracles, vocabulary := $vocab,
          req := fun r ($O : SigabaNeo.Oracle) ($implF : ℕ → SigabaNeo.Impl $sigN (SigabaNeo.Oracle.ops $O))
            ($I : ℕ → SigabaNeo.OracleImpl (SigabaNeo.Oracle.ops $O)) => ($req : $reqT → Prop) r })
  return mkNullNode (algDecls ++ #[sigDecl] ++ reqDecls ++ #[primDecl])

/-! ### Oracles -/

declare_syntax_cat sgb_oitem (behavior := both)
syntax (name := oState) &"state" many1Indent(sgb_field) : sgb_oitem
syntax (name := oPublicBody) &"public " &"algorithm " sgbMethod : sgb_oitem
syntax (name := oPrivateBody) &"private " &"algorithm " sgbMethod : sgb_oitem
syntax (name := oPublic) &"public " &"algorithms" many1Indent(sgbAlg) : sgb_oitem
syntax (name := oPrivate) &"private " &"algorithms" many1Indent(sgbAlg) : sgb_oitem
syntax (name := oCost) &"cost" many1Indent(ident " := " term) : sgb_oitem
syntax (name := oDef) "def " ident (ppSpace Lean.Parser.Term.funBinder)* " := " term : sgb_oitem
syntax (name := oGame) &"game " ident (ppSpace sgbGameArg)* " := " sgbScript : sgb_oitem
syntax (name := oProperty) &"property " ident " := " sgb_claim : sgb_oitem

/-- `sigaba oracle O where items`. -/
syntax (name := sgbOracle) (docComment)? "sigaba " &"oracle " ident " where" (sgbSlots)?
  many1Indent(sgb_oitem) : command

/-- Replace `|x|` (written as an absolute value) by the length of the query word `q`. -/
def queryLength (q : Ident) (e : Syntax) : MacroM Syntax :=
  e.replaceM fun s => do
    -- Mathlib's `|a|` notation.
    if s.getKind == `«term|___|» then
      return some (← `((List.length $q))).raw
    return none

/-- Expand a `sigaba oracle` block. -/
def expandOracle (stx : Syntax) : MacroM Syntax := do
  let doc? : Option (TSyntax ``Lean.Parser.Command.docComment) := stx[0].getOptional?.map (⟨·⟩)
  let X : Ident := ⟨stx[3]⟩
  let binders ← settingBinders stx
  let items := stx[6].getArgs
  let κ := kappa
  let mut pubs : Array AlgRow := #[]
  let mut privs : Array AlgRow := #[]
  let mut fields : Array DirectOracle.Field := #[]
  let mut methods : Array Syntax := #[]
  let mut costs : Array (Name × Syntax) := #[]
  let mut defs : Array Syntax := #[]
  let mut gameStx : Array Syntax := #[]
  let mut props : Array Syntax := #[]
  for it in items do
    match it.getKind with
    | ``oPublic | ``oPrivate =>
      for r in it[2].getArgs do
        let row : AlgRow := ⟨⟨r[0]⟩, r[2].getSepArgs.map (⟨·⟩), r[6].getSepArgs.map (⟨·⟩), false⟩
        if it.getKind == ``oPublic then pubs := pubs.push row else privs := privs.push row
    | ``oState =>
      for f in it[1].getArgs do
        let field ← DirectOracle.field f
        let name := field.name.getId.eraseMacroScopes
        if name == `κ || (slotRows stx).any (·[0].getId.eraseMacroScopes == name) then
          Macro.throwErrorAt f "oracle state cannot shadow a setting or κ"
        if fields.any (·.name.getId.eraseMacroScopes == name) then
          Macro.throwErrorAt f "duplicate oracle state variable"
        fields := fields.push field
    | ``oPublicBody | ``oPrivateBody =>
      let m := it[2]
      -- Without a result annotation, games see the encoded reply as a word.
      let ty : Term ← if m[4].isNone then `(SigabaNeo.DSL.Bits) else pure ⟨m[4][1]⟩
      let out ← `(sgbVar| sgbAnswer : $ty)
      let row : AlgRow := ⟨⟨m[0]⟩, m[2].getSepArgs.map (⟨·⟩), #[out], false⟩
      if it.getKind == ``oPublicBody then pubs := pubs.push row else privs := privs.push row
      methods := methods.push m
    | ``oCost =>
      for c in it[1].getArgs do
        costs := costs.push (c[0].getId.eraseMacroScopes, c[2])
    | ``oDef => defs := defs.push it
    | ``oGame => gameStx := gameStx.push it
    | ``oProperty => props := props.push it
    | _ => Macro.throwErrorAt it "unknown item"
  let rows := pubs ++ privs
  if rows.isEmpty then Macro.throwErrorAt stx "an oracle needs algorithms"
  let n := rows.size
  let direct := !methods.isEmpty
  if (!fields.isEmpty || direct) && methods.size != n then
    Macro.throwErrorAt X "a stateful oracle needs a body for every algorithm"
  if direct then
    let mut names := #[]
    for r in rows do
      let name := r.name.getId.eraseMacroScopes
      if names.contains name then Macro.throwErrorAt r.name "duplicate oracle algorithm"
      names := names.push name
    let mut charged := #[]
    for (name, e) in costs do
      unless names.contains name do Macro.throwErrorAt e "cost for an unknown oracle algorithm"
      if charged.contains name then Macro.throwErrorAt e "duplicate oracle cost"
      charged := charged.push name
  let q := mkIdent `sgbQ
  let costFns : Array Term ← rows.mapM fun r => do
    if direct && costs.isEmpty then return ← `(fun _ _ => (0 : ℕ))
    let some (_, e) := costs.find? (·.1 == r.name.getId.eraseMacroScopes)
      | Macro.throwErrorAt r.name "every algorithm needs a cost"
    let e : Term := ⟨← queryLength q e⟩
    `(fun ($κ : ℕ) ($q : SigabaNeo.DSL.Bits) => ($e : ℕ))
  let pubFlags : Array Term ← (List.range n).toArray.mapM fun i =>
    if i < pubs.size then `(true) else `(false)
  let I := mkIdent `sgbI
  let ext ← `(fun $κ:ident => SigabaNeo.DSL.Ext.ofImpl $(quote n) ![$pubFlags,*] ($I $κ))
  let games ← gameStx.mapM (gameDefn #[] (← `(0)))
  let scope (exs : Array Ident) (body : Term) : MacroM Term := do
    let mut k ← wrapLocals games defs (← shadowExs exs body)
    for (r, i) in rows.zipIdx.reverse do
      let xs := r.ins.map varName
      let tys ← r.ins.mapM varType
      let poly := tys.any fun t => t.raw.isIdent && t.raw.getId.eraseMacroScopes == `α
      let enc ← xs.mapM fun x => `(SigabaNeo.DSL.bits $x)
      let word ← if enc.size == 1 then pure enc[0]! else `(SigabaNeo.encodeTuple [$enc,*])
      let out ← outType r.outs
      let call ← if direct then
          `((SigabaNeo.DSL.StatefulOracle.call $(quote i) $word : SigabaNeo.DSL.Call $out))
        else `((SigabaNeo.DSL.Call.oracle $(quote i) $word : SigabaNeo.DSL.Call $out))
      let bs ← (xs.zip tys).mapM fun (x, t) => `(Lean.Parser.Term.funBinder| ($x : $t))
      let α := mkIdent `α
      let fn ← if poly then `(fun {$α : Type} [SigabaNeo.DSL.HasBits $α] $bs* => $call)
        else if bs.isEmpty then pure call else `(fun $bs* => $call)
      k ← `(let $(r.name):ident := $fn; $k)
    `(let sgbPw : SigabaNeo.DSL.Bits := SigabaNeo.DSL.bits (SigabaNeo.DSL.unary $κ); $k)
  let cx : ClaimCtx := {
    scope, games, ext
    -- In an oracle's own games the adversary has only message and game channels.
    -- DecisionHard counts the machine steps for these queries with no extra charge (§4.3).
    advOps := ← `(0)
    advCost := ← `(fun _ _ => 0)
    input := ← `(fun $κ:ident => SigabaNeo.DSL.bits (SigabaNeo.DSL.unary $κ))
    progOps := ← `(0)
    progCost := ← `(fun _ _ => 0)
    strategies := true }
  let mut decls : Array Syntax := #[]
  let mut claims ← props.mapM fun p => transClaim cx #[] p[3]
  if direct then
    let model := mkIdent (X.getId ++ `model)
    let stateTy ← tupleType (fields.map (·.ty))
    let init ← DirectOracle.initial fields
    let steps ← rows.mapM fun r => do
      let some m := methods.find? (·[0].getId.eraseMacroScopes == r.name.getId.eraseMacroScopes)
        | Macro.throwErrorAt r.name "missing oracle algorithm body"
      DirectOracle.method fields stateTy m
    let modelBody ← wrapLocals #[] defs (← `(({ init := $init, step := ![$steps,*] } :
      SigabaNeo.DSL.StatefulOracle $(quote n) $stateTy)))
    decls := decls.push (← `(command|
      set_option linter.unusedVariables false in
      noncomputable def $model:ident $binders:bracketedBinder* ($κ : ℕ) :
          SigabaNeo.DSL.StatefulOracle $(quote n) $stateTy := $modelBody))
    let args : Array Term := (slotRows stx).map fun r => ⟨r[0]⟩
    let concrete ← `($I = fun $κ:ident => SigabaNeo.DSL.StatefulOracle.toImpl
      (@$model $args* $κ))
    claims := #[concrete] ++ claims
  let holds ← if claims.isEmpty then `(True) else
    claims.pop.foldrM (fun c acc => `($c ∧ $acc)) claims.back!
  let oracle ← `(command|
    set_option linter.unusedVariables false in
    $[$doc?:docComment]? noncomputable def $X:ident $binders:bracketedBinder* : SigabaNeo.Oracle where
      ops := $(quote n)
      isPublic := ![$pubFlags,*]
      cost := fun $κ:ident i => (![$costFns,*] : Fin $(quote n) → ℕ → SigabaNeo.DSL.Bits → ℕ) i $κ
      Holds := fun ($I : ℕ → SigabaNeo.OracleImpl $(quote n)) => $holds)
  return mkNullNode (decls.push oracle)

/-! ### Named settings -/

/-- Report repeated keys before generating a declaration or a match. -/
def checkFresh (atKey : Syntax) (keys : Array Name) (key : Name) : CommandElabM Unit := do
  if keys.contains key then throwErrorAt atKey "duplicate entry `{key}`"

structure BlockInfo where
  kind : SyntaxNodeKind
  slots : Array Name
  source : String
  deriving Inhabited

/-- The syntax and settings of DSL declarations, including imported blocks. -/
initialize sourceExt : SimplePersistentEnvExtension (Name × BlockInfo) (NameMap BlockInfo) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, s) => m.insert n s
    addImportedFn := fun as => as.foldl (fun m a => a.foldl (fun m (n, s) => m.insert n s) m) {}
  }

def templateInfo (id : Syntax) (kind : SyntaxNodeKind) (label : String) :
    CommandElabM (Name × Array Name) := do
  let full ← liftCoreM (realizeGlobalConstNoOverload id)
  let some info := (sourceExt.getState (← getEnv)).find? full | throwErrorAt id
    "`{full}` was not declared by `sigaba {label}`"
  unless info.kind == kind do throwErrorAt id "expected a `sigaba {label}` declaration"
  return (full, info.slots)

/-- Check the exact set of keys before elaboration, even when a missing setting
could have been inferred by unification. -/
def configured (id : Syntax) (kind : SyntaxNodeKind) (label : String)
    (rows : Array Syntax) : CommandElabM Term := do
  let (full, slots) ← templateInfo id kind label
  let mut seen := #[]
  let mut args := #[]
  for row in rows do
    let n := row[0].getId.eraseMacroScopes
    checkFresh row[0] seen n
    unless slots.contains n do throwErrorAt row[0] "`{full}` has no slot `{n}`"
    seen := seen.push n
    let arg ← `(Lean.Parser.Term.namedArgument| ($(mkIdent n):ident := $(⟨row[2]⟩)))
    args := args.push (⟨arg.raw⟩ : Term)
  for n in slots do
    unless seen.contains n do throwErrorAt id "missing slot `{n}` of `{full}`"
  return Syntax.mkApp (mkCIdent full) args

syntax sgbSettings := many1Indent(ident " := " term)

def settingRows (s : Syntax) : Array Syntax :=
  if let some values := s.getOptional? then values[0].getArgs else #[]

/-! ### Assumptions -/

declare_syntax_cat sgb_aform (behavior := both)
syntax (name := aDecision) &"decision " "(" ident " : " term ")" " := " sgbScript : sgb_aform
syntax (name := aSearch) &"search " " := " sgbScript : sgb_aform
syntax (name := aAlias) &"alias " ident (colGt sgbSettings)? : sgb_aform

/-- The decision world is local to the game and never an external parameter. -/
syntax (name := sgbAssumption) (docComment)? "sigaba " &"assumption " ident " where" (sgbSlots)?
  ppIndent(ppLine sgb_aform) : command

/-- Check that an assumption script is non-interactive. -/
def checkAssumption (kind : Kind) (ss : Array Syntax) : MacroM Unit := do
  let mut received := false
  for s in ss do
    match s.getKind with
    | ``sOracle | ``sEach | ``sRequire | ``sClose | ``sVar | ``sAssign =>
      Macro.throwErrorAt s "an assumption has no game oracles, variables or `require`"
    | ``sSend => if received then Macro.throwErrorAt s "an assumption sends nothing after the answer"
    | ``sDraw =>
      if s[2].isIdent && s[2].getId.eraseMacroScopes == `receive then
        if kind == .dist then Macro.throwErrorAt s "a decision assumption receives nothing"
        if received then Macro.throwErrorAt s "a search assumption receives one answer"
        received := true
    | _ => pure ()

/-- Expand a `sigaba assumption` block. -/
def elabAssumption (stx : Syntax) : CommandElabM Unit := do
  let doc? : Option (TSyntax ``Lean.Parser.Command.docComment) := stx[0].getOptional?.map (⟨·⟩)
  let X : Ident := ⟨stx[3]⟩
  let bs ← liftMacroM (settingBinders stx)
  let f := stx[6]
  let value ← if f.getKind == ``aAlias then
      configured f[1] ``sgbAssumption "assumption" (settingRows f[2])
    else liftMacroM do
      let search := f.getKind == ``aSearch
      let sc := if search then f[2] else f[7]
      let ss := scriptStmts sc
      let kind : Kind := if search then .event else .dist
      unless scriptKind ss == kind do
        Macro.throwErrorAt sc (if search then "a search assumption ends with `return …`"
          else "a decision assumption does not `return`")
      checkAssumption kind ss
      let game ← transStmts kind {} ss.toList
      if search then `(SigabaNeo.DSL.AssumptionGame.search $game)
      else `(SigabaNeo.DSL.AssumptionGame.decision fun ($(⟨f[2]⟩):ident : $(⟨f[4]⟩)) => $game)
  elabCommand (← `(command|
    $[$doc?:docComment]? noncomputable def $X:ident $bs:bracketedBinder* :
      SigabaNeo.DSL.AssumptionGame := $value))

/-! ### Problems -/

declare_syntax_cat sgb_family_item (behavior := both)
syntax (name := fSetting) ident " := " term : sgb_family_item
syntax (name := fStrengthLedger) (priority := high) &"strength " &"ledger" : sgb_family_item
syntax (name := fStrength) &"strength " term : sgb_family_item

syntax sgbRegFixed := "(" &"regime" " := " term ")"
syntax sgbRegWhere := " where " term
syntax sgbRegSpec := sgbRegFixed <|> sgbRegWhere
syntax sgbFamItems := colGt many1Indent(sgb_family_item)

syntax sgbFamBinderHead := ident ppSpace bracketedBinder " := "
syntax sgbFamBinder := atomic(sgbFamBinderHead) ident sgbFamItems

syntax sgbFamAssignHead := ident " := "
syntax sgbFamAssignTail := sgbRegSpec <|> sgbFamItems
syntax sgbFamAssign := atomic(sgbFamAssignHead) ident (sgbFamAssignTail)?

syntax sgbFamBare := ident (sgbRegSpec)?

/-- A family can either bind explicit settings (`A [(θ : T)] := Assump` with indented slot values,
where `κ` is the size variable) or name a `HasRegime` assumption directly (`Assump`,
`Assump where pred`, `Assump (regime := r₀)`, optionally aliased `A := Assump …`). -/
syntax sgbFamily := sgbFamBinder <|> sgbFamAssign <|> sgbFamBare
syntax sgbMediation := "(" &"mediated" " := " term ")"
syntax sgbAllowedOracle := ident " := " ident (sgbMediation)? (colGt sgbSettings)?

declare_syntax_cat sgb_pitem (behavior := both)
syntax (name := pHole) !&"assumptions" !&"oracles" ident (ppSpace colGt ident)* " := " "?" :
  sgb_pitem
syntax (name := pFamilies) (priority := high) &"assumptions" many1Indent(sgbFamily) : sgb_pitem
syntax (name := pOracles) (priority := high) &"oracles" many1Indent(sgbAllowedOracle) : sgb_pitem
syntax (name := pFill) ident " := " !"?" term : sgb_pitem

/-- How an assumption's regime space was declared in `sigaba problem`. -/
inductive AssumptionMode where
  | explicit
  | unrestricted
  | filtered
  | fixed
  deriving Inhabited, BEq

inductive FamilyStrengthSpec where
  | explicit (rate : Term)
  | ledger

/-- Trailing atomic component of an identifier (`Lattices.LWE` → `LWE`). -/
def trailingSimpleName : Name → Option Name
  | .str _ s => some (Name.mkSimple s)
  | _ => none

open Lean Elab Term Meta in
/-- Construct an explicit-settings assumption family (`A [(θ : T)] := Assump` with indented
settings), either with an inline `strength` or via `LedgerManaged`. -/
def explicitFamilyTerm (atKey : Syntax) (binder? : Option Syntax) (assumpId : Syntax)
    (fields : Array Syntax) : CommandElabM (Term × Bool) := do
  let mut rate? : Option FamilyStrengthSpec := none
  let mut settings := #[]
  for field in fields do
    if field.getKind == ``fStrength then
      if rate?.isSome then throwErrorAt field "duplicate strength"
      rate? := some (.explicit ⟨field[1]⟩)
    else if field.getKind == ``fStrengthLedger then
      if rate?.isSome then throwErrorAt field "duplicate strength"
      rate? := some .ledger
    else settings := settings.push field
  match rate? with
  | some (.explicit rate) =>
    let game ← configured assumpId ``sgbAssumption "assumption" settings
    if let some b := binder? then
      match (⟨b⟩ : TSyntax ``Lean.Parser.Term.bracketedBinder) with
      | `(bracketedBinder| ($θ:ident : $T)) =>
        let t ← `(fun ($θ:ident : $T) => ($rate : SigabaNeo.Size .bound))
        return (← `(SigabaNeo.DSL.register $T (fun $θ:ident $kappa:ident => $game) $t), false)
      | _ => throwErrorAt b "expected one shape binder `(θ : T)`"
    else
      let t ← `(fun (_ : Unit) => ($rate : SigabaNeo.Size .bound))
      return (← `(SigabaNeo.DSL.register Unit (fun _ $kappa:ident => $game) $t), false)
  | _ =>
    let some b := binder? | throwErrorAt atKey "missing strength"
    match (⟨b⟩ : TSyntax ``Lean.Parser.Term.bracketedBinder) with
    | `(bracketedBinder| ($θ:ident : $T)) =>
      let hasInst ← liftTermElabM do
        let ty ← elabType T
        synthesizeSyntheticMVarsNoPostponing
        let cls ← mkAppM ``SigabaNeo.DSL.LedgerManaged #[← instantiateMVars ty]
        return (← synthInstance? cls).isSome
      unless hasInst do
        throwErrorAt atKey "missing strength"
      let game ← configured assumpId ``sgbAssumption "assumption" settings
      let t ← `(fun ($θ:ident : $T) =>
        (SigabaNeo.DSL.LedgerManaged.envelope $θ : SigabaNeo.Size .bound))
      return (← `(SigabaNeo.DSL.register $T (fun $θ:ident $kappa:ident => $game) $t), true)
    | _ => throwErrorAt b "expected one shape binder `(θ : T)`"

open Lean Elab Term Meta in
/-- Elaborate a concise `HasRegime` assumption row (`Assump`, `Assump where pred`, or
`Assump (regime := r₀)`), emitting problem-scoped helper definitions so predicates like
`(·.PolyModulus)` and fixed regimes elaborate directly against the assumption's `Regime` type. -/
def regimeFamilyTerm (probFull : Name) (localName : Name) (atKey : Syntax) (assumpId : Syntax)
    (spec? : Option Syntax) : CommandElabM (Term × AssumptionMode) := do
  let (assumpFull, slots) ← templateInfo assumpId ``sgbAssumption "assumption"
  if slots.isEmpty then
    throwErrorAt atKey "missing strength"
  unless slots.size == 1 do
    throwErrorAt assumpId "missing slot `{slots[0]!}` of `{assumpFull}`"
  let famDeclName := probFull ++ `_assumption ++ localName
  let mode ← liftTermElabM do
    let assumpConst ← mkConstWithFreshMVarLevels assumpFull
    let assumpTy ← whnf (← inferType assumpConst)
    let .forallE _ paramTy _ _ := assumpTy
      | throwErrorAt assumpId "expected a single-slot assumption `{assumpFull}`"
    let cls ← mkAppM ``SigabaNeo.DSL.HasRegime #[paramTy]
    let some inst ← synthInstance? cls
      | throwErrorAt assumpId
          "missing slot `{slots[0]!}` of `{assumpFull}` (`{paramTy}` has no `HasRegime` instance)"
    let regimeTy ← whnf (← mkAppOptM ``SigabaNeo.DSL.HasRegime.Regime #[paramTy, some inst])
    let (famExpr, m) ← match spec? with
      | none =>
        let e ← mkAppOptM ``SigabaNeo.DSL.registerRegime #[paramTy, some inst, assumpConst]
        pure (← instantiateMVars e, AssumptionMode.unrestricted)
      | some s =>
        if s.getKind == ``sgbRegWhere then
          let predTy ← mkArrow regimeTy (mkSort .zero)
          let predExpr ← elabTermEnsuringType s[1] predTy
          synthesizeSyntheticMVarsNoPostponing
          let predExpr ← instantiateMVars predExpr
          if predExpr.hasMVar then
            throwErrorAt s[1] "could not elaborate regime constraint"
          let e ← mkAppOptM ``SigabaNeo.DSL.registerRegimeWhere
            #[paramTy, some inst, assumpConst, predExpr]
          pure (← instantiateMVars e, AssumptionMode.filtered)
        else
          let r0Expr ← elabTermEnsuringType s[3] regimeTy
          synthesizeSyntheticMVarsNoPostponing
          let r0Expr ← instantiateMVars r0Expr
          if r0Expr.hasMVar then
            throwErrorAt s[3] "could not elaborate fixed regime"
          let eqPred ← withLocalDeclD `r regimeTy fun r => do
            mkLambdaFVars #[r] (← mkEq r r0Expr)
          let subTy ← instantiateMVars (← mkAppM ``Subtype #[eqPred])
          let rflPf ← mkEqRefl r0Expr
          let subVal ← instantiateMVars
            (← mkAppOptM ``Subtype.mk #[regimeTy, eqPred, r0Expr, rflPf])
          let fixedName := probFull ++ `_fixedRegime ++ localName
          addDecl <| .defnDecl {
            name := fixedName, levelParams := [], type := subTy, value := subVal
            hints := .abbrev, safety := .safe }
          modifyEnv fun env => addNoncomputable env fixedName
          let e ← mkAppOptM ``SigabaNeo.DSL.registerFixedRegime
            #[paramTy, some inst, assumpConst, r0Expr]
          pure (← instantiateMVars e, AssumptionMode.fixed)
    if famExpr.hasMVar then
      throwErrorAt atKey "could not elaborate assumption family `{localName}`"
    addDecl <| .defnDecl {
      name := famDeclName, levelParams := [], type := mkConst ``SigabaNeo.Assumption
      value := famExpr, hints := .abbrev, safety := .safe }
    modifyEnv fun env => addNoncomputable env famDeclName
    return m
  return (mkCIdent famDeclName, mode)

/-- Parse and elaborate one `sgbFamily` row, returning `(atSyntax, localName, term, isLedger, mode)`. -/
def elabFamilyRow (probFull : Name) (row : Syntax) :
    CommandElabM (Syntax × Name × Term × Bool × AssumptionMode) := do
  let f := row[0]
  if f.getKind == ``sgbFamBinder then
    let head := f[0]
    let atKey := head[0]
    let n := atKey.getId.eraseMacroScopes
    let (fam, isLedger) ← explicitFamilyTerm atKey (some head[1]) f[1] f[2][0].getArgs
    return (atKey, n, fam, isLedger, .explicit)
  else if f.getKind == ``sgbFamAssign then
    let head := f[0]
    let atKey := head[0]
    let n := atKey.getId.eraseMacroScopes
    let assumpId := f[1]
    match f[2].getOptional? with
    | none =>
      let (fam, mode) ← regimeFamilyTerm probFull n atKey assumpId none
      return (atKey, n, fam, true, mode)
    | some tail =>
      let inner := tail[0]
      if inner.getKind == ``sgbRegSpec then
        let (fam, mode) ← regimeFamilyTerm probFull n atKey assumpId (some inner[0])
        return (atKey, n, fam, true, mode)
      else
        let (fam, isLedger) ← explicitFamilyTerm atKey none assumpId inner[0].getArgs
        return (atKey, n, fam, isLedger, .explicit)
  else
    let assumpId := f[0]
    let some n := trailingSimpleName assumpId.getId.eraseMacroScopes
      | throwErrorAt assumpId "expected an assumption identifier"
    let spec? := f[1].getOptional?.map (·[0])
    let (fam, mode) ← regimeFamilyTerm probFull n assumpId assumpId spec?
    return (assumpId, n, fam, true, mode)

/-- Check a table against the constructors of a primitive's enumeration. -/
def checkTable (atKey : Syntax) (label : String) (enumName : Name) (keys : Array Name) :
    CommandElabM Unit := do
  let .inductInfo e ← getConstInfo enumName | throwErrorAt atKey "expected a primitive enumeration"
  for i in [:keys.size] do
    let key := keys[i]!
    checkFresh atKey keys[:i] key
    unless e.ctors.contains (enumName ++ key) do
      throwErrorAt atKey "unknown {label} `{key}`"
  for c in e.ctors do
    let key := c.replacePrefix enumName .anonymous
    unless keys.contains key do throwErrorAt atKey "missing {label} `{key}`"

/-- `sigaba problem X : P where items`. -/
syntax (name := sgbProblem) (docComment)? "sigaba " &"problem " ident
  " : " ident " where" many1Indent(sgb_pitem) : command

/-- What a submission needs to know about a problem. -/
structure ProblemInfo where
  /-- The primitive. -/
  prim : Name
  /-- The assumptions allowed, by problem-local name. -/
  assumptions : Array Name
  /-- Assumptions whose strength is governed externally by `AssumptionLedger`. -/
  ledgerAssumptions : Array Name := #[]
  /-- Per-assumption regime mode for concise `HasRegime` declarations. -/
  assumptionModes : Array (Name × AssumptionMode) := #[]
  /-- The oracles allowed, by problem-local name. -/
  oracles : Array Name
  deriving Inhabited

/-- The problems declared so far. -/
initialize problemExt :
    SimplePersistentEnvExtension (Name × ProblemInfo) (NameMap ProblemInfo) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, s) => m.insert n s
    addImportedFn := fun as => as.foldl (fun m a => a.foldl (fun m (n, s) => m.insert n s) m) {}
  }

/-- A slot whose values depend on `κ` (a type slot or a function class): its values are written
with `κ` free. -/
def isIndexed (ty : Expr) : MetaM Bool := do
  match ty with
  | .forallE _ d b _ =>
    if !(d.isConstOf ``Nat) then return false
    if b.isSort then return true
    return b.getAppFn.isConstOf ``SigabaNeo.DSL.FunctionClass
  | _ => return false

/-- A value written with `κ` free, for a slot of type `ty`. -/
def indexedValue (ty : Expr) (v : Term) : MetaM Term := do
  if ← isIndexed ty then `(fun $kappa:ident => $v) else pure v

open Term Meta in
/-- Elaborate a `sigaba problem` block. -/
def elabProblem (stx : Syntax) : CommandElabM Unit := do
  let doc? : Option (TSyntax ``Lean.Parser.Command.docComment) := stx[0].getOptional?.map (⟨·⟩)
  let X : Ident := ⟨stx[3]⟩
  let P : Ident := ⟨stx[5]⟩
  let full := (← getCurrNamespace) ++ X.getId
  let items := stx[7].getArgs.map (unchoice #[``pFamilies, ``pOracles, ``pHole])
  let (pName, settings) ← templateInfo P ``sgbPrimitive "primitive"
  let mut fills : Array (Name × Syntax) := #[]
  let mut holes : Array Name := #[]
  let mut asNames : Array Name := #[]
  let mut ledgerAsNames : Array Name := #[]
  let mut asModes : Array (Name × AssumptionMode) := #[]
  let mut orNames : Array Name := #[]
  let mut asTerms : Array Term := #[]
  let mut oracleTerms : Array Term := #[]
  let mut slots : Array Name := #[]
  let mut sawImpl := false
  for it in items do
    match it.getKind with
    | ``pHole =>
      let xs := #[it[0]] ++ it[1].getArgs
      if xs[0]!.getId.eraseMacroScopes == `cost then
        throwErrorAt it "costs are computed from the implementation circuit; remove the cost hole"
      for x in xs do
        let n := flatName x.getId
        if settings.contains n then throwErrorAt x "the problem must fill slot `{n}`"
        checkFresh x slots n
        slots := slots.push n
        if n == `implementation then sawImpl := true else holes := holes.push n
    | ``pFamilies =>
      for row in it[1].getArgs do
        let (atKey, n, fam, isLedger, mode) ← elabFamilyRow full row
        checkFresh atKey (asNames ++ orNames) n
        asNames := asNames.push n
        asTerms := asTerms.push fam
        asModes := asModes.push (n, mode)
        if isLedger then ledgerAsNames := ledgerAsNames.push n
    | ``pOracles =>
      for row in it[1].getArgs do
        let n := row[0].getId.eraseMacroScopes
        checkFresh row[0] (asNames ++ orNames) n
        orNames := orNames.push n
        let mut oracle ← configured row[2] ``sgbOracle "oracle" (settingRows row[4])
        if let some access := row[3].getOptional? then
          let witness : Term := ⟨access[3]⟩
          oracle ← `(SigabaNeo.DSL.mediated $oracle $witness)
        oracleTerms := oracleTerms.push oracle
    | _ =>
      let n := flatName it[0].getId
      if n == `sgbOracles then
        throwErrorAt it "declare allowed oracles in the `oracles` block"
      checkFresh it[0] slots n
      slots := slots.push n
      fills := fills.push (n, it[2])
  for n in settings do
    unless fills.any (·.1 == n) do throwErrorAt X "missing slot `{n}` of `{pName}`"
  unless sawImpl do throwErrorAt X "a problem leaves `implementation := ?` to submissions"
  let k := asNames.size
  let asN := mkIdent (X.getId ++ `assumptions)
  let regN := mkIdent (X.getId ++ `registry)
  elabCommand (← `(command|
    set_option linter.unusedVariables false in
    noncomputable def $asN:ident :
      Fin $(quote k) → SigabaNeo.Assumption := ![$asTerms,*]))
  elabCommand (← `(command|
    set_option linter.unusedVariables false in
    noncomputable def $regN:ident :
      SigabaNeo.Registry := SigabaNeo.Registry.of $asN))
  -- `X.premise.A (θ : Shape) σ T`: a premise on family `A`, its shape type reduced
  -- (so that `θ` elaborates against it).
  for j in [0:k] do
    let family ← `($asN ($(quote j) : Fin $(quote k)))
    let shape ← `(SigabaNeo.Assumption.Shape $family)
    -- Project the original strength. In particular, never elaborate a user's rate twice.
    let rate ← `(SigabaNeo.Assumption.H $family)
    let prem ← `(fun (θ : $shape) (σ : SigabaNeo.Subst) (T : SigabaNeo.Size .bound) =>
      ({ n := ($(quote j) : Fin $(quote k)), θ := θ, σ := σ, T := T } :
        SigabaNeo.Premise $regN))
    for (kind, stx) in #[ (`strength, rate), (`premise, prem) ] do
      let pn := full ++ kind ++ asNames[j]!
      runTermElabM fun _ => do
        let v ← Term.elabTerm stx none
        Term.synthesizeSyntheticMVarsNoPostponing
        -- Reduce the projection so a closed rate can be decided directly.
        let v ← Meta.whnf (← instantiateMVars v)
        let ty ← instantiateMVars (← Meta.inferType v)
        let ty ← match ty with
          | .forallE n d b bi => pure (.forallE n (← Meta.whnf d) b bi)
          | t => pure t
        addDecl <| .defnDecl {
          name := pn, levelParams := [], type := ty, value := v
          hints := .abbrev, safety := .safe }
        modifyEnv fun env => addNoncomputable env pn
  let oracleList : Term ← `([$oracleTerms,*])
  runTermElabM fun _ => do
    let pTy ← inferType (← mkConstWithFreshMVarLevels pName)
    let mut used : Array Name := #[]
    let mut args : Array Expr := #[]
    let mut ty := pTy
    let mut hs : Array Expr := #[]
    let mut lctx ← getLCtx
    -- Walk the primitive's binders, introducing the holes as locals.
    repeat
      match ty with
      | .forallE n d b bi =>
        let n := n.eraseMacroScopes
        let d := d.headBeta
        let v ← withLCtx lctx (← getLocalInstances) do
          if n == `sgbOracles then
            let v ← elabTermEnsuringType oracleList d
            synthesizeSyntheticMVarsNoPostponing
            return some (← instantiateMVars v)
          if let some (_, v) := fills.find? (·.1 == n) then
            -- A setting carries its declared type, even when that type happens
            -- to be a family `ℕ → Type`. Only the `types` notation inserts `κ`.
            let value ← if settings.contains n then pure (⟨v⟩ : Term) else indexedValue d ⟨v⟩
            let v ← elabTermEnsuringType value d
            synthesizeSyntheticMVarsNoPostponing
            return some (← instantiateMVars v)
          if bi.isInstImplicit && !(d.hasAnyFVar fun f => hs.any (·.fvarId! == f)) then
            try return some (← synthInstance d)
            catch e => throwErrorAt X "could not synthesize {d}: {e.toMessageData}"
          return none
        match v with
        | some v =>
          if fills.any (·.1 == n) then used := used.push n
          args := args.push v
          ty := b.instantiate1 v
        | none =>
          unless holes.contains n || bi.isInstImplicit do
            throwErrorAt X "the slot `{n}` of `{pName}` is neither filled nor a hole"
          if holes.contains n then used := used.push n
          let fv ← mkFreshFVarId
          lctx := lctx.mkLocalDecl fv n d bi
          let x := mkFVar fv
          hs := hs.push x
          args := args.push x
          ty := b.instantiate1 x
      | _ => break
    for (n, v) in fills do
      unless used.contains n do throwErrorAt v "`{pName}` has no slot `{n}`"
    for n in holes do
      unless used.contains n do throwErrorAt X "`{pName}` has no slot `{n}`"
    withLCtx lctx (← getLocalInstances) do
      let body := mkAppN (← mkConstWithFreshMVarLevels pName) args
      let value ← instantiateMVars (← mkLambdaFVars hs body)
      if value.hasMVar then throwErrorAt X "could not elaborate the problem"
      let type ← instantiateMVars (← inferType value)
      addDecl <| .defnDecl {
        name := full, levelParams := [], type, value
        hints := .regular 0, safety := .safe }
      modifyEnv fun env => addNoncomputable env full
      if let some d := doc? then addDocStringCore full (← getDocStringText d)
  modifyEnv fun env => problemExt.addEntry env
    (full, { prim := pName, assumptions := asNames, ledgerAssumptions := ledgerAsNames,
             assumptionModes := asModes, oracles := orNames })

/-! ### Submissions -/

syntax sgbPremShape := "(" &"shape" " := " term ")"
syntax sgbPremProof := "," &"proof" " := " term
syntax sgbPremRegime := "(" &"regime" " := " term (sgbPremProof)? ")"
syntax sgbPremArg := atomic(sgbPremShape) <|> sgbPremRegime

syntax sgbPremAtWith := " at " &"size " term " with " term
syntax sgbPremWith := " with " term
syntax sgbPremRate := sgbPremAtWith <|> sgbPremWith

declare_syntax_cat sgb_premise (behavior := both)
syntax (name := prem) ident (sgbPremArg)? (sgbPremRate)? : sgb_premise

declare_syntax_cat sgb_cost_row
syntax ident " := " term : sgb_cost_row
syntax str " := " term : sgb_cost_row
syntax sgbCostLet := "let " ident " := " term

declare_syntax_cat sgb_proof (behavior := both)
syntax (name := prCosts) (priority := high) &"costs" many1Indent(sgb_cost_row) : sgb_proof
syntax (name := prRealized) (priority := high) &"realized" " := " term : sgb_proof
syntax (name := prCircuit) (priority := high) &"circuit" " := " term : sgb_proof
syntax (name := prDet) (priority := high) &"deterministic" " := " term : sgb_proof
syntax (name := prValid) (priority := high) &"valid" " := " term : sgb_proof
syntax (name := prReq) ident " := " term : sgb_proof

declare_syntax_cat sgb_sitem (behavior := both)
syntax (name := sNothing) ident " assumes " &"nothing" : sgb_sitem
syntax (name := sAssumes) ident " assumes " sgb_premise,+ : sgb_sitem
syntax (name := sFill) ident+ " := " term : sgb_sitem
syntax (name := sCosts) (priority := high) &"costs"
  many1Indent(sgbCostLet <|> sgb_cost_row) : sgb_sitem
syntax (name := sProof) (priority := high) &"proof" many1Indent(sgb_proof) : sgb_sitem

/-- `sigaba submission U : X where items`. -/
syntax (name := sgbSubmission) (docComment)? "sigaba " &"submission " ident
  " : " ident " where" many1Indent(sgb_sitem ";"?) : command

/-- The same name syntax is used in the formula and proof blocks. A quoted
string can name helpers whose names are not Lean identifiers. -/
private def costEntries (rows : Array Syntax) : CommandElabM (Array (Name × Term)) := do
  let mut entries : Array (Name × Term) := #[]
  for row in rows do
    let name := match row[0].isStrLit? with
      | some s => Name.mkSimple s
      | none => flatName row[0].getId
    if name.getString!.isEmpty then throwErrorAt row[0] "empty algorithm name"
    checkFresh row[0] (entries.map Prod.fst) name
    entries := entries.push (name, ⟨row[2]⟩)
  return entries

/-- Bind κ and shared Size expressions around the formula list only. The
certificate still contains exactly one row for each algorithm. -/
private def costTerms (block : Syntax) (proofs : Array (Name × Term)) :
    CommandElabM (Term × Term) := do
  let mut bindings : Array (Ident × Term) := #[]
  let mut fields : Array Syntax := #[]
  for item in block[1].getArgs do
    if item.getKind == ``sgbCostLet then
      unless fields.isEmpty do throwErrorAt item "place cost bindings before the algorithm rows"
      let x : Ident := ⟨item[1]⟩
      let n := x.getId.eraseMacroScopes
      unless n.isAtomic do throwErrorAt x "expected a simple cost binding name"
      if n == `κ then throwErrorAt x "cannot rebind the security parameter `κ`"
      checkFresh x (bindings.map fun (y, _) => y.getId.eraseMacroScopes) n
      bindings := bindings.push (x, ⟨item[3]⟩)
    else
      fields := fields.push item
  if fields.isEmpty then throwErrorAt block "a `costs` block needs an algorithm row"
  let formulas ← costEntries fields
  for (name, pf) in proofs do
    unless formulas.any (·.1 == name) do
      throwErrorAt pf "cost proof for unknown algorithm `{name}`"
  let rows ← formulas.mapM fun (name, e) =>
    `(($(quote name.getString!), ($e : SigabaNeo.Size)))
  let body ← bindings.foldrM (fun (x, e) rest =>
    `(let $x:ident : SigabaNeo.Size := $e; $rest)) (← `([$rows,*]))
  let table ← `(let $kappa:ident := SigabaNeo.Size.kappa; $body)
  let mut cert ← `(fun _ h => (List.not_mem_nil h).elim)
  for (name, e) in formulas.reverse do
    let some (_, pf) := proofs.find? (·.1 == name)
      | throwErrorAt e "missing cost proof for `{name}`"
    cert ← `(SigabaNeo.Circuit.HasNandCosts.cons (by decide +kernel) $pf $cert)
  return (table, cert)

/-- A proof in a field has the goal for the named constructor, independent of row order. -/
def proofCases (T : Ident) (fields : Array (Name × Term)) (goal : Term) :
    CommandElabM Term := do
  if fields.isEmpty then return ← `(fun (i : $T) => nomatch i)
  let alts ← fields.mapM fun (n, pf) => do
    let c := mkIdent (T.getId ++ n)
    `(Lean.Parser.Term.matchAltExpr| | $c:ident => ($pf : $goal $c))
  `(fun (i : $T) => (match i with $alts:matchAlt* : $goal i))

/-- Resolve each alias in the named problem. The default case copies the original
strength into the premise. An explicit request must be covered at the substituted size. -/
def premiseList (probName : Name) (info : ProblemInfo)
    (ps : Array Syntax) : CommandElabM (Array Term × Term) := do
  let mut vs := #[]
  let mut ds := #[]
  for p in ps do
    let h := p[0].getId.eraseMacroScopes
    unless info.assumptions.contains h do
      throwErrorAt p[0] "`{probName}` does not allow assumption `{h}`"
    let mode := ((info.assumptionModes.find? (·.1 == h)).map Prod.snd).getD .explicit
    let θ : Term ← match p[1].getOptional? with
      | none =>
        match mode with
        | .explicit => `(())
        | .fixed => pure (mkCIdent (probName ++ `_fixedRegime ++ h))
        | .unrestricted =>
          throwErrorAt p[0] "assumption `{h}` allows any regime; specify `(regime := …)`"
        | .filtered =>
          throwErrorAt p[0]
            "assumption `{h}` requires `(regime := …)` satisfying its `where` constraint"
      | some argBox =>
        let arg := argBox[0]
        let isShape := arg.getKind == ``sgbPremShape
        let rTerm : Term := ⟨arg[3]⟩
        let pf? : Option (Syntax × Term) :=
          if isShape then none
          else arg[4].getOptional?.map fun pfNode => (pfNode, ⟨pfNode[3]⟩)
        match mode with
        | .explicit | .unrestricted =>
          if let some (pfStx, _) := pf? then
            throwErrorAt pfStx "`proof :=` is only used with `where`-restricted regime assumptions"
          pure rTerm
        | .filtered =>
          if isShape then
            pure rTerm
          else if let some (_, pfTerm) := pf? then
            `(⟨$rTerm, $pfTerm⟩)
          else
            `(⟨$rTerm, by
                first
                | decide +kernel
                | decide
                | rfl
                | simp
                | fail "cannot automatically prove the problem's `where` regime constraint; pass `(regime := …, proof := …)`"⟩)
        | .fixed =>
          if isShape then
            pure rTerm
          else if let some (_, pfTerm) := pf? then
            `(⟨$rTerm, $pfTerm⟩)
          else
            `(⟨$rTerm, by
                first
                | rfl
                | decide +kernel
                | decide
                | fail "supplied regime does not match the problem's fixed regime"⟩)
    let pn := mkIdent (probName ++ `premise ++ h)
    let sn := mkIdent (probName ++ `strength ++ h)
    let strength ← `($sn $θ)
    if let some rateBox := p[2].getOptional? then
      let rate := rateBox[0]
      let (sizeTerm, growthTerm) : Term × Term :=
        if rate.getKind == ``sgbPremAtWith then (⟨rate[2]⟩, ⟨rate[4]⟩)
        else (kappa, ⟨rate[1]⟩)
      ds := ds.push (← `($pn $θ size($sizeTerm) $growthTerm))
      vs := vs.push (← `(show SigabaNeo.Size.covers $strength size($sizeTerm)
        $growthTerm from by
          unfold $sn:ident
          first
          | decide +kernel
          | fail "cannot certify the requested strength, supply `valid := …` in the proof block"))
    else
      if info.ledgerAssumptions.contains h then
        throwErrorAt p[0]
          "assumption `{h}` has no problem-local strength (governed by AssumptionLedger); specify `with …`"
      ds := ds.push (← `($pn $θ SigabaNeo.Subst.identity $strength))
      vs := vs.push (← `(SigabaNeo.DSL.initial_valid $strength))
  let v ← vs.foldrM (fun h rest => `(List.forall_mem_cons.mpr ⟨$h, $rest⟩))
    (← `(fun _ h => (List.not_mem_nil h).elim))
  return (ds, v)

open Term Meta in
/-- Elaborate a `sigaba submission` block. -/
def elabSubmission (stx : Syntax) : CommandElabM Unit := do
  let doc? : Option (TSyntax ``Lean.Parser.Command.docComment) := stx[0].getOptional?.map (⟨·⟩)
  let U : Ident := ⟨stx[3]⟩
  let probHead : Ident := ⟨stx[5]⟩
  let items := stx[7].getArgs.map fun i => unchoice #[``sNothing, ``sProof, ``sCosts] i[0]
  let probName ← liftCoreM (realizeGlobalConstNoOverload probHead)
  let some info := (problemExt.getState (← getEnv)).find? probName
    | throwErrorAt probHead "`{probName}` was not declared by `sigaba problem`"
  -- Every remaining binder is a hole, or an instance for a type hole.
  let holeTys ← liftTermElabM do
    let ty ← inferType (← mkConstWithFreshMVarLevels probName)
    forallTelescopeReducing ty fun xs _ => do
      let mut out : Array (Name × Bool) := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        unless d.binderInfo.isInstImplicit do
          out := out.push (d.userName.eraseMacroScopes, ← isIndexed d.type)
      return out
  let mut fills : Array (Name × Term) := #[]
  let mut impl? : Option Term := none
  let mut paper? : Option Term := none
  let mut uses : Array Syntax := #[]
  let mut deps : Array (Name × Array Syntax) := #[]
  let mut reqProofs : Array (Name × Term) := #[]
  let mut costs? : Option Syntax := none
  let mut params? : Option Term := none
  let mut costProofs? : Option (Array (Name × Term)) := none
  let mut custom? : Option Term := none
  let mut realized? : Option Term := none
  let mut circuit? : Option Term := none
  let mut det? : Option Term := none
  let mut valid? : Option Term := none
  let mut slots : Array Name := #[]
  let mut sawProof := false
  for it in items do
    match it.getKind with
    | ``sNothing => deps := deps.push (it[0].getId.eraseMacroScopes, #[])
    | ``sAssumes => deps := deps.push (it[0].getId.eraseMacroScopes, it[2].getSepArgs)
    | ``sCosts =>
      if costs?.isSome then throwErrorAt it "duplicate `costs` block"
      costs? := some it
    | ``sProof =>
      if sawProof then throwErrorAt it "duplicate proof block"
      sawProof := true
      for proof in it[1].getArgs do
        let row := unchoice #[``prValid, ``prCircuit, ``prRealized, ``prDet, ``prCosts] proof
        match row.getKind with
        | ``prCosts =>
          if costProofs?.isSome then throwErrorAt row "duplicate `costs` proof block"
          costProofs? := some (← costEntries row[1].getArgs)
        | ``prRealized =>
          if realized?.isSome then throwErrorAt row "duplicate realization proof"
          realized? := some ⟨row[2]⟩
        | ``prCircuit =>
          if circuit?.isSome then throwErrorAt row "duplicate circuit proof"
          circuit? := some ⟨row[2]⟩
        | ``prDet =>
          if det?.isSome then throwErrorAt row "duplicate determinism proof"
          det? := some ⟨row[2]⟩
        | ``prValid =>
          if valid?.isSome then throwErrorAt row "duplicate validity proof"
          valid? := some ⟨row[2]⟩
        | _ => reqProofs := reqProofs.push (row[0].getId.eraseMacroScopes, ⟨row[2]⟩)
    | ``sFill =>
      for x in it[0].getArgs do
        let n := flatName x.getId
        checkFresh x slots n
        slots := slots.push n
        if n == `implementation then impl? := some ⟨it[2]⟩
        else if n == `circuits then custom? := some ⟨it[2]⟩
        else if n == `costs then
          throwErrorAt x "use a `costs` block with one `algorithm := expression` per line"
        else if n == `nandParameters then params? := some ⟨it[2]⟩
        else if n == `paper then paper? := some ⟨it[2]⟩
        else if n == `oracles then
          match (⟨it[2]⟩ : Term) with
          | `([$os,*]) => uses := os.getElems.map (·.raw)
          | _ => throwErrorAt it[2] "`oracles := [O₁, …]`"
        else fills := fills.push (n, ⟨it[2]⟩)
    | _ => throwErrorAt it "unknown item"
  let some impl := impl? | throwErrorAt U "a submission needs `implementation := …`"
  checkTable U "premise list for" (info.prim ++ `Req) (deps.map Prod.fst)
  let mut named : Array (TSyntax ``Lean.Parser.Term.namedArgument) := #[]
  for (n, indexed) in holeTys do
    let some (_, v) := fills.find? (·.1 == n)
      | throwErrorAt U "the hole `{n}` of `{probName}` is not filled"
    let v ← if indexed then `(fun $kappa:ident => $v) else pure v
    named := named.push (← `(Lean.Parser.Term.namedArgument| ($(mkIdent n):ident := $v)))
  for (n, v) in fills do
    unless holeTys.any (·.1 == n) do throwErrorAt v "`{probName}` has no hole `{n}`"
  let P : Term := Syntax.mkApp probHead (named.map (⟨·.raw⟩))
  let R := mkIdent (probName ++ `registry)
  let families := mkIdent (probName ++ `assumptions)
  let mut useIdx : Array Term := #[]
  let mut selected : Array Name := #[]
  for o in uses do
    unless o.isIdent do throwErrorAt o "expected a problem-local oracle name"
    let h := o.getId.eraseMacroScopes
    let some i := info.oracles.idxOf? h | throwErrorAt o "`{probName}` does not allow oracle `{h}`"
    checkFresh o selected h
    selected := selected.push h
    useIdx := useIdx.push (← `((⟨$(quote i), by decide⟩ : Fin $(quote info.oracles.size))))
  let reqT := mkIdent (info.prim ++ `Req)
  let mut depAlts := #[]
  let mut validProofs := #[]
  for (r, ps) in deps do
    let (ds, v) ← premiseList probName info ps
    let alt ← `(Lean.Parser.Term.matchAltExpr| | $(mkIdent (reqT.getId ++ r)):ident => [$ds,*])
    depAlts := depAlts.push alt
    validProofs := validProofs.push (r, v)
  unless sawProof do throwErrorAt U "a submission needs a `proof` block"
  checkTable U "requirement proof for" reqT.getId (reqProofs.map Prod.fst)
  let some formulas := costs? | throwErrorAt U "a submission needs a `costs` block"
  let some proofs := costProofs? | throwErrorAt U "the proof block needs a `costs` block"
  let (costs, costProof) ← costTerms formulas proofs
  let params ← match params? with
    | some p => pure p
    | none => `(SigabaNeo.Circuit.NandParameters.empty)
  let depsFn ← if depAlts.isEmpty then `(fun (r : $reqT) => nomatch r) else
    `(fun (r : $reqT) => match r with $depAlts:matchAlt*)
  let dataN := mkIdent (U.getId ++ `data)
  let targetN := mkIdent (U.getId ++ `target)
  let u : Term := ⟨dataN.raw⟩
  let paper ← match paper? with
    | some term => pure term
    | none => `(SigabaNeo.Paper.Book.trace)
  let (circuits, realized) ← match custom?, realized? with
    | some c, some h => pure (c, h)
    | none, none => do
      let c ← `(SigabaNeo.Circuit.Direct.Family.empty)
      let h ← `(SigabaNeo.Circuit.Direct.Family.empty_correct $impl (by decide))
      pure (c, h)
    | _, _ => throwErrorAt U "provide both circuits and the corresponding realized proof"
  elabCommand (← `(command|
    set_option linter.unusedVariables false in
    noncomputable def $dataN:ident :
        SigabaNeo.Submission ($P) ($R) where
      uses := [$useIdx,*]
      circuit := $impl
      deps := $depsFn
      paper := $paper
      circuits := $circuits))
  elabCommand (← `(command|
    def $targetN:ident : Prop :=
      SigabaNeo.Submission.Goal ($P) $families $u))
  -- Keep the exact rows visible to the reporter. Coverage is checked by the kernel
  -- independently of the supplied proof, which must certify the submitted networks.
  let costN := mkIdent (U.getId ++ `costs)
  elabCommand (← `(command|
    set_option linter.unusedVariables false in
    theorem $costN:ident : SigabaNeo.Submission.HasNandCosts $u $costs $params :=
      ⟨by
        first
        | decide +kernel
        | fail "`costs` must list each implementation algorithm exactly once, including helpers",
       $costProof⟩))
  let req ← proofCases reqT reqProofs (← `(SigabaNeo.DSL.Proves $u))
  let circuitPf ← match circuit? with
    | some pf => pure pf
    | none => `(by decide)
  let detPf ← match det? with
    | some pf => pure pf
    | none => `(by decide)
  let valid ← match valid? with
    | some pf => pure pf
    | none =>
      proofCases reqT validProofs (← `(fun i => ∀ d ∈ SigabaNeo.Submission.deps $u i,
            SigabaNeo.Premise.Valid (SigabaNeo.Registry.initial $families) d))
  elabCommand (← `(command|
    $[$doc?:docComment]? theorem $U:ident : $targetN :=
      ⟨SigabaNeo.DSL.spec_of ($circuitPf : SigabaNeo.Circuit.Implementation.Valid
          (SigabaNeo.Submission.circuit $u))
        (by decide : SigabaNeo.Submission.Matches $u)
        ($realized : SigabaNeo.Submission.Realized $u)
        ($detPf : SigabaNeo.Submission.Deterministic $u) $req, $valid⟩))
  -- The gate independently checks this again. A hardness premise is an input
  -- to the corresponding requirement, never a Lean axiom.
  let full := (← getCurrNamespace) ++ U.getId
  let proof ← getConstInfo full
  unless proof.levelParams.isEmpty && proof.type == Lean.mkConst (full ++ `target) do
    throwErrorAt U "a submission must be a closed theorem without external arguments"
  let cert := full ++ `costs
  unless (← getConstInfo cert).levelParams.isEmpty do
    throwErrorAt costs "the NAND cost theorem must be closed"
  for name in [full, cert] do
    for ax in ← Lean.collectAxioms name do
      if ax == ``sorryAx then throwErrorAt U "`{name}` cannot depend on `sorry`"
      unless SigabaNeo.Check.standardAxioms.contains ax do
        throwErrorAt U "`{name}` cannot depend on the axiom `{ax}`"

/-! ### Elaboration and `#sigaba_show` -/

/-- A `section` variable or an implicit binder must not silently turn a block
into a parameterized declaration. Preserve the namespace and open declarations. -/
def closedBlock (stx : Syntax) (body : CommandElabM Unit) : CommandElabM Unit :=
  withScope (fun s => { s with
    varDecls := #[], varUIds := #[], includedVars := [], omittedVars := []
    levelNames := [], opts := s.opts.setBool `autoImplicit false }) do
    let id := stx[3].getId.eraseMacroScopes
    let file : System.FilePath := ← getFileName
    unless id.isAtomic && file.fileName == some (id.getString! ++ ".lean") do
      throwErrorAt stx[3] "expected a simple sigaba name matching the file name `{file.fileName.getD file.toString}` (without `.lean`)"
    let mut names := #[]
    if #[``sgbPrimitive, ``sgbAssumption, ``sgbOracle].contains stx.getKind then
      for row in slotRows stx do
        let n := row[0].getId.eraseMacroScopes
        checkFresh row[0] names n
        unless n.isAtomic do throwErrorAt row[0] "expected a simple slot name"
        if #[`sgbOracles, `implementation, `oracles, `cost, `κ, `costs,
            `nandParameters].contains n then
          throwErrorAt row[0] "reserved slot name `{n}`"
        names := names.push n
    let full := (← getCurrNamespace) ++ stx[3].getId
    body
    let info : BlockInfo := { kind := stx.getKind, slots := names, source := stx.reprint.getD "" }
    modifyEnv fun env => sourceExt.addEntry env (full, info)

@[command_elab sgbPrimitive] def elabPrimitiveCmd : CommandElab := fun stx =>
  closedBlock stx do elabCommand (← liftMacroM (expandPrimitive stx))

@[command_elab sgbOracle] def elabOracleCmd : CommandElab := fun stx =>
  closedBlock stx do elabCommand (← liftMacroM (expandOracle stx))

@[command_elab sgbAssumption] def elabAssumptionCmd : CommandElab := fun stx =>
  closedBlock stx (elabAssumption stx)

@[command_elab sgbProblem] def elabProblemCmd : CommandElab := fun stx =>
  closedBlock stx (elabProblem stx)

@[command_elab sgbSubmission] def elabSubmissionCmd : CommandElab := fun stx =>
  closedBlock stx (elabSubmission stx)

/-- `#sigaba_show X`: the DSL block that defined `X`. -/
syntax (name := sgbShow) "#sigaba_show " ident : command

elab_rules : command
  | `(command| #sigaba_show $X:ident) => do
    let n ← liftCoreM (realizeGlobalConstNoOverload X)
    match (sourceExt.getState (← getEnv)).find? n with
    | some s => logInfo m!"{s.source}"
    | none => throwErrorAt X "{n} was not defined by a `sigaba` block"

end SigabaNeo.DSL.Surface
