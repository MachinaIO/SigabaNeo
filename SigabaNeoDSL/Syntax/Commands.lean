import SigabaNeoDSL.Syntax.Script
import SigabaNeoDSL.Syntax.Growth
import SigabaNeoDSL.Vocab.Model
import Mathlib.Tactic.DeriveFintype

/-!
# The commands `sigaba primitive`, `sigaba assumption`, `sigaba register`, `sigaba model claim`

See docs/DSL.md, §5 and §6. Each command expands to ordinary declarations whose values are the
`SigabaNeoDSL.Vocab` data (`PrimitiveSpec`, `AssumptionGame`, `register`); `#sigaba_show X`
prints the block that defined `X`.

**`sigaba primitive X (binders) where items`** declares

* `X.Alg` (one constructor per algorithm, named as in the table) and `X.sig`;
* `X.Req` (one constructor per requirement);
* `X (binders) : Primitive`.

Inside the block the index is `n`; every binder whose type is `ℕ → _` (a schedule) stands for its
value at `n`; `impl` is the implementation at `n`; algorithms are functions returning calls
(`AlgCall`), and `def`s are local definitions.
-/

namespace SigabaNeo.DSL.Surface

open Lean Elab Command

/-- `c returns v`: the deterministic call `c` returns `v`. -/
syntax:50 term:51 " returns " term:51 : term
macro_rules | `($c returns $v) => `(SigabaNeo.DSL.AlgCall.Returns $c $v)

/-! ### Primitives -/

/-- A row of the algorithm table. -/
syntax sgbAlg := ident "(" sgbVar,* ")" " → " "(" sgbVar,* ")" (&" random")? " × " term:max

declare_syntax_cat sgb_form (behavior := both)
syntax (name := fPrWins) &"Pr" "[" &"wins" "]" " ≤ " term : sgb_form
syntax (name := fPrGuess) &"Pr" "[" &"guess" "]" " ≤ " term : sgb_form
syntax (name := fWinsAt) &"wins " "at " term : sgb_form
syntax (name := fIndistAt) &"indistinguishable " "at " term : sgb_form

declare_syntax_cat sgb_item (behavior := both)
syntax (name := iGiven) &"given " term : sgb_item
syntax (name := iAlgs) &"algorithms" many1Indent(sgbAlg) : sgb_item
syntax (name := iDef) "def " ident (ppSpace Lean.Parser.Term.funBinder)* " := " term : sgb_item
syntax (name := iReqGame) &"requirement " ident " : " sgb_form " := " sgbScript : sgb_item
syntax (name := iReqProp) &"requirement " ident " := " term : sgb_item

/-- `sigaba primitive X (binders) where items`. -/
syntax (name := sgbPrimitive) (docComment)? "sigaba " &"primitive " ident (ppSpace bracketedBinder)*
  " where" many1Indent(sgb_item) : command

/-- An algorithm row. -/
structure AlgRow where
  name : Ident
  ins : Array (TSyntax ``sgbVar)
  outs : Array (TSyntax ``sgbVar)
  random : Bool
  runs : Term

/-- The schedules among the binders: names bound with a type `ℕ → _`. -/
def schedules (bs : Array Syntax) : Array Ident := Id.run do
  let mut out := #[]
  for b in bs do
    if b.getKind == ``Lean.Parser.Term.explicitBinder then
      let ty := b[2][1]
      let isSched := ty.getKind == ``Lean.Parser.Term.arrow &&
        (ty[0].isOfKind `Lean.Parser.Term.nat || (ty[0].isIdent && ty[0].getId == `Nat) ||
          (ty[0].reprint.getD "").contains 'ℕ')
      if isSched then
        for x in b[1].getArgs do
          if x.isIdent then out := out.push ⟨x⟩
  return out

/-- `let x := x n` for every schedule. -/
def shadow (sched : Array Ident) (k : Term) : MacroM Term := do
  let n := mkIdent `n
  sched.foldrM (fun x acc => `(let $x:ident := $x $n; $acc)) k

/-- The type of an algorithm's outputs. -/
def outType (outs : Array (TSyntax ``sgbVar)) : MacroM Term := do
  tupleType (← outs.mapM varType)

/-- `Fintype` of an enumeration, from the list of its constructors. -/
def fintypeOf (T : Ident) (cs : Array Ident) : MacroM Syntax := do
  let cs : Array Term := cs.map fun c => mkIdent (T.getId ++ c.getId.eraseMacroScopes)
  -- Named after the type: anonymous instances in one namespace clash across files.
  let inst := mkIdent (T.getId ++ `instFintype)
  `(command| instance $inst:ident : Fintype $T := Fintype.ofList [$cs,*] (by intro x; cases x <;> simp))

/-- Expand a `sigaba primitive` block. -/
def expandPrimitive (stx : Syntax) : MacroM Syntax := do
  let doc? : Option (TSyntax ``Lean.Parser.Command.docComment) := stx[0].getOptional?.map (⟨·⟩)
  let X : Ident := ⟨stx[3]⟩
  let binders := stx[4].getArgs
  let items := stx[6].getArgs
  let sched := schedules binders
  let n := mkIdent `n
  let real := mkIdent `real
  let mk (s : String) : Ident := mkIdent (X.getId ++ Name.mkSimple s)
  -- Items.
  let mut given? : Option Term := none
  let mut rows : Array AlgRow := #[]
  let mut defs : Array Syntax := #[]
  let mut reqs : Array Syntax := #[]
  for it in items do
    match it.getKind with
    | ``iGiven => given? := some ⟨it[1]⟩
    | ``iAlgs =>
      for r in it[1].getArgs do
        let row : AlgRow := ⟨⟨r[0]⟩, r[2].getSepArgs.map (⟨·⟩), r[6].getSepArgs.map (⟨·⟩),
          !r[8].isNone, ⟨r[10]⟩⟩
        rows := rows.push row
    | ``iDef => defs := defs.push it
    | ``iReqGame | ``iReqProp => reqs := reqs.push it
    | _ => Macro.throwErrorAt it "unknown item"
  let some given := given? | Macro.throwErrorAt stx "a primitive needs `given (…)`"
  -- `given (a, b, …)` is the flat tuple `encodeTuple [encode a, encode b, …]`; `given t`, `encode t`.
  let given ← match given with
    | `(($a, $bs,*)) => do
      let ws ← (#[a] ++ bs.getElems).mapM fun t => `(SigabaNeo.DSL.encode $t)
      `((SigabaNeo.encodeTuple [$ws,*] : SigabaNeo.DSL.Word))
    | _ => pure given
  if rows.isEmpty then Macro.throwErrorAt stx "a primitive needs `algorithms`"
  let algT := mk "Alg"
  let sigN := mk "sig"
  let reqT := mk "Req"
  let ctor (T : Ident) (c : Ident) : Ident := mkIdent (T.getId ++ c.getId.eraseMacroScopes)
  -- `X.Alg`, `X.sig`.
  let algCtors : Array Ident := rows.map (·.name)
  let algCs ← algCtors.mapM fun c => do
    let c := mkIdent c.getId.eraseMacroScopes
    `(Lean.Parser.Command.ctor| | $c:ident)
  let algDecl ← `(command| inductive $algT:ident where $algCs:ctor* deriving DecidableEq)
  let algFin ← fintypeOf algT algCtors
  let sigAlts ← rows.mapM fun r => do
    let ins : Array Term := r.ins.map fun v => quote (varName v).getId.eraseMacroScopes.toString
    let outs : Array Term := r.outs.map fun v => quote (varName v).getId.eraseMacroScopes.toString
    `(Lean.Parser.Term.matchAltExpr| | $(ctor algT r.name):ident =>
        { name := $(quote r.name.getId.eraseMacroScopes.toString), inputs := [$ins,*],
          outputs := [$outs,*], randomized := $(quote r.random) })
  let sigDecl ← `(command| def $sigN:ident : $algT → SigabaNeo.AlgSig $sigAlts:matchAlt*)
  -- `X.Req`.
  let reqNames : Array Ident := reqs.map fun r => ⟨r[1]⟩
  let reqCs ← reqNames.mapM fun c => do
    let c := mkIdent c.getId.eraseMacroScopes
    `(Lean.Parser.Command.ctor| | $c:ident)
  let reqDecl ← `(command| inductive $reqT:ident where $reqCs:ctor* deriving DecidableEq)
  let reqFin ← fintypeOf reqT reqNames
  -- The given word and the run counts.
  let pwOf ← `(fun ($n : ℕ) => $(← shadow sched (← `(SigabaNeo.DSL.encode $given))))
  let runsAlts ← rows.mapM fun r => do
    `(Lean.Parser.Term.matchAltExpr| | $(ctor algT r.name):ident => ($(r.runs) : ℕ))
  let runsFn ← `(fun ($n : ℕ) (a : $algT) => $(← shadow sched (← `(match a with $runsAlts:matchAlt*))))
  -- The scope of a requirement at index `n` with the implementation `impl`.
  let implF := mkIdent `sgbImpl
  let scope (sim : Option (Ident × Array (TSyntax ``sgbVar) × Array (TSyntax ``sgbVar)))
      (body : Term) : MacroM Term := do
    let mut k := body
    for d in defs.reverse do
      let bs : Array Syntax := d[2].getArgs
      k ← if bs.isEmpty then `(let $(⟨d[1]⟩):ident := $(⟨d[4]⟩); $k)
        else `(let $(⟨d[1]⟩):ident := fun $(bs.map (⟨·⟩))* => $(⟨d[4]⟩); $k)
    if let some (S, ins, outs) := sim then
      let xs := ins.map varName
      let tys ← ins.mapM varType
      let enc ← xs.mapM fun x => `(SigabaNeo.DSL.encode $x)
      let ty ← tys.foldrM (fun t acc => `($t → $acc)) (← `(SigabaNeo.DSL.AlgCall $(← outType outs)))
      let call ← `(SigabaNeo.DSL.AlgCall.ofMachine (sgbSim $n) sgbPw [$enc,*])
      let fn ← if xs.isEmpty then pure call else `(fun $(xs.map (⟨·.raw⟩))* => $call)
      k ← `(let $S:ident : $ty := $fn; $k)
    for r in rows.reverse do
      let xs := r.ins.map varName
      let tys ← r.ins.mapM varType
      let enc ← xs.mapM fun x => `(SigabaNeo.DSL.encode $x)
      let ty ← tys.foldrM (fun t acc => `($t → $acc)) (← `(SigabaNeo.DSL.AlgCall $(← outType r.outs)))
      let call ← `(SigabaNeo.DSL.AlgCall.ofImpl ($implF $n) $(ctor algT r.name) sgbPw [$enc,*])
      let fn ← if xs.isEmpty then pure call else `(fun $(xs.map (⟨·.raw⟩))* => $call)
      k ← `(let $(r.name):ident : $ty := $fn; $k)
    k ← `(let sgbPw := SigabaNeo.DSL.encode $given; $k)
    shadow sched k
  -- The requirements.
  let reqAlts ← reqs.mapM fun r => do
    let name : Ident := ⟨r[1]⟩
    let prop ← match r.getKind with
      | ``iReqProp => do `(∀ $n:ident : ℕ, $(← scope none ⟨r[3]⟩))
      | _ => do
        let form := r[3]
        let ss := scriptStmts r[5]
        let simSig (s : Syntax) : Ident × Array (TSyntax ``sgbVar) × Array (TSyntax ``sgbVar) :=
          (⟨s[1]⟩, s[3].getSepArgs.map (⟨·⟩), s[7].getSepArgs.map (⟨·⟩))
        let (sim, ss) := match ss.toList with
          | s :: rest => if s.getKind == ``sSimulator then (some (simSig s), rest)
              else (none, ss.toList)
          | [] => (none, [])
        let ops := Syntax.mkNumLit (toString (countOracles ss.toArray + 1))
        let kind := if form.getKind == ``fPrWins || form.getKind == ``fWinsAt then Kind.win
          else Kind.guess
        let game ← transStmts kind #[] ss
        let game ← if kind == Kind.guess then `(fun ($real : Bool) => $game) else pure game
        let prop ← match form.getKind with
          | ``fPrWins => do
            `(∀ $n:ident : ℕ, $(← scope sim (← `(SigabaNeo.DSL.PrWinsLe $ops $game sgbPw $(⟨form[5]⟩)))))
          | ``fPrGuess => do
            `(∀ $n:ident : ℕ, $(← scope sim (← `(SigabaNeo.DSL.PrGuessLe $ops $game sgbPw $(⟨form[5]⟩)))))
          | ``fWinsAt => do
            `(SigabaNeo.DSL.WinsAt $ops (fun $n:ident => $(← scope sim game)) $pwOf $(⟨form[2]⟩))
          | _ => do
            `(SigabaNeo.DSL.IndistAt $ops (fun $n:ident => $(← scope sim game)) $pwOf $(⟨form[2]⟩))
        if sim.isSome then `(∃ sgbSim : ℕ → SigabaNeo.Machine, $prop) else pure prop
    `(Lean.Parser.Term.matchAltExpr| | $(ctor reqT name):ident => $prop)
  let bs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := binders.map (⟨·⟩)
  let primDecl ← `(command|
    set_option linter.unusedVariables false in
    $[$doc?:docComment]? noncomputable def $X:ident $bs:bracketedBinder* : SigabaNeo.Primitive :=
      SigabaNeo.DSL.PrimitiveSpec.toPrimitive
        { Alg := $algT, sig := $sigN, given := $pwOf, runs := $runsFn, Req := $reqT,
          req := fun r ($implF : ℕ → SigabaNeo.Impl $sigN) => match r with $reqAlts:matchAlt* })
  return mkNullNode #[algDecl, algFin, sigDecl, reqDecl, reqFin, primDecl]

/-! ### Assumptions -/

declare_syntax_cat sgb_aform (behavior := both)
syntax (name := aIndist) &"indistinguishable" : sgb_aform
syntax (name := aWins) &"wins" : sgb_aform

/-- `sigaba assumption X (binders) : indistinguishable := script` (or `: wins`). -/
syntax (name := sgbAssumption) (docComment)? "sigaba " &"assumption " ident (ppSpace bracketedBinder)*
  " : " sgb_aform " := " sgbScript : command

/-- `sigaba assumption X (binders) := game`: an instance of another assumption. -/
syntax (name := sgbAssumptionAlias) (docComment)? "sigaba " &"assumption " ident (ppSpace bracketedBinder)*
  " := " term : command

/-- Check that an assumption script is non-interactive (docs/DSL.md, §6.1). -/
def checkAssumption (kind : Kind) (ss : Array Syntax) : MacroM Unit := do
  let mut received := false
  for s in ss do
    match s.getKind with
    | ``sOracle | ``sRequire | ``sClose | ``sSimulator =>
      Macro.throwErrorAt s "an assumption has no oracles, `require` or simulator"
    | ``sSend => if received then Macro.throwErrorAt s "an assumption sends nothing after the answer"
    | ``sDraw =>
      if s[2].isIdent && s[2].getId.eraseMacroScopes == `receive then
        if kind == .guess then Macro.throwErrorAt s "a decision assumption receives nothing"
        if received then Macro.throwErrorAt s "a search assumption receives one answer"
        received := true
    | _ => pure ()

macro_rules
  | `(command| $[$doc?:docComment]? sigaba assumption $X:ident $bs:bracketedBinder* : $f:sgb_aform := $sc:sgbScript) => do
    let ss := scriptStmts sc
    let kind : Kind := if f.raw.getKind == ``aWins then .win else .guess
    checkAssumption kind ss
    let game ← transStmts kind #[] ss.toList
    if kind == .win then
      `(command| $[$doc?:docComment]? noncomputable def $X:ident $bs:bracketedBinder* :
          SigabaNeo.DSL.AssumptionGame := .search $game)
    else
      `(command| $[$doc?:docComment]? noncomputable def $X:ident $bs:bracketedBinder* :
          SigabaNeo.DSL.AssumptionGame := .decision fun $(mkIdent `real):ident => $game)
  | `(command| $[$doc?:docComment]? sigaba assumption $X:ident $bs:bracketedBinder* := $t:term) =>
    `(command| $[$doc?:docComment]? noncomputable def $X:ident $bs:bracketedBinder* :
        SigabaNeo.DSL.AssumptionGame := $t)

/-! ### Registration -/

/-- `sigaba register X (θ : Shape) strength t at size n := game`. -/
syntax (name := sgbRegister) (docComment)? "sigaba " &"register " ident (ppSpace bracketedBinder)?
  ppIndent(ppLine &"strength " term) ppIndent(ppLine "at " &"size " ident " := " term) : command

macro_rules
  | `(command| $[$doc?:docComment]? sigaba register $X:ident $[$b?:bracketedBinder]? strength $t at size $n:ident := $g) =>
    match b? with
    | some b => match b with
      | `(bracketedBinder| ($θ:ident : $T)) =>
        `(command| $[$doc?:docComment]? noncomputable def $X:ident : SigabaNeo.Assumption :=
            SigabaNeo.DSL.register $T (fun $θ:ident $n:ident => $g) (fun $θ:ident => $t))
      | _ => Macro.throwErrorAt b "the shape is one binder `(θ : T)`"
    | none =>
      `(command| $[$doc?:docComment]? noncomputable def $X:ident : SigabaNeo.Assumption :=
          SigabaNeo.DSL.register Unit (fun _ $n:ident => $g) (fun _ => $t))

/-! ### Model claims -/

/-- One item of a model claim; each starts a line and its term stays right of that column. -/
declare_syntax_cat sgb_mitem (behavior := both)
syntax (name := mModel) withPosition(&"model " "at " &"size " ident " := " colGt term) : sgb_mitem
syntax (name := mGame) withPosition(&"game " "at " &"size " ident " : " sgb_aform " := " colGt term) :
  sgb_mitem
syntax (name := mImpl) withPosition(&"implementation " "at " &"size " ident " := " colGt term) :
  sgb_mitem
syntax (name := mStrength) withPosition(&"strength " colGt term) : sgb_mitem
syntax (name := mProof) withPosition(&"proof " colGt term) : sgb_mitem

/-- `sigaba model claim X (binders) with k oracles` and the items `model`, `game`,
`implementation`, `strength`, `proof` (docs/DSL.md, §6.3). -/
syntax (name := sgbModelClaim) (docComment)? "sigaba " &"model " &"claim " ident
  (ppSpace bracketedBinder)* " with " num &" oracles" (ppIndent(ppLine sgb_mitem))* : command

macro_rules
  | `(command| $[$doc?:docComment]? sigaba model claim $X:ident $bs:bracketedBinder* with $k:num oracles $items:sgb_mitem*) => do
    let mut model? : Option (TSyntax `term) := none
    let mut game? : Option (TSyntax `term) := none
    let mut impl? : Option (TSyntax `term) := none
    let mut strength? : Option (TSyntax `term) := none
    let mut proof? : Option (TSyntax `term) := none
    for it in items do
      match it with
      | `(sgb_mitem| model at size $n:ident := $t) =>
        model? := some (← `(fun _ $n:ident => $t))
      | `(sgb_mitem| game at size $n:ident : $f:sgb_aform := $t) =>
        if f.raw.getKind == ``aWins then
          game? := some (← `(fun _ $n:ident => SigabaNeo.OracleGame.search $t))
        else
          game? := some (← `(fun _ $n:ident => SigabaNeo.OracleGame.decision ($t true) ($t false)))
      | `(sgb_mitem| implementation at size $n:ident := $t) =>
        impl? := some (← `(fun _ $n:ident => $t))
      | `(sgb_mitem| strength $t) => strength? := some (← `(fun _ => $t))
      | `(sgb_mitem| proof $t) => proof? := some (← `(fun _ => $t))
      | _ => Macro.throwErrorAt it "unknown item"
    let need (o : Option (TSyntax `term)) (w : String) : MacroM (TSyntax `term) :=
      match o with
      | some t => pure t
      | none => Macro.throwError s!"a model claim needs a `{w}` item"
    let model ← need model? "model"
    let game ← need game? "game"
    let impl ← need impl? "implementation"
    let strength ← need strength? "strength"
    let proof ← need proof? "proof"
    `(command| $[$doc?:docComment]? noncomputable def $X:ident $bs:bracketedBinder* :
        SigabaNeo.ModelClaim $k where
      Shape := Unit
      game := $game
      model := $model
      implementation := $impl
      strength := $strength
      modelProof := $proof)

/-! ### Elaboration and `#sigaba_show` -/

/-- The source of each block, by the name it defines. -/
initialize sourceExt : SimplePersistentEnvExtension (Name × String) (NameMap String) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, s) => m.insert n s
    addImportedFn := fun as => as.foldl (fun m a => a.foldl (fun m (n, s) => m.insert n s) m) {}
  }

/-- Record the source of a block. -/
def recordSource (stx : Syntax) (X : Syntax) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let n := ns ++ X.getId
  let src := stx.reprint.getD ""
  modifyEnv fun env => sourceExt.addEntry env (n, src)

elab_rules : command
  | `(command| $[$_:docComment]? sigaba primitive $X:ident $_* where $_*) => do
    let stx ← getRef
    recordSource stx X
    elabCommand (← liftMacroM (expandPrimitive stx))

/-- `#sigaba_show X`: the DSL block that defined `X`. -/
syntax (name := sgbShow) "#sigaba_show " ident : command

elab_rules : command
  | `(command| #sigaba_show $X:ident) => do
    let n ← liftCoreM (realizeGlobalConstNoOverload X)
    match (sourceExt.getState (← getEnv)).find? n with
    | some s => logInfo m!"{s}"
    | none => throwErrorAt X "{n} was not defined by a `sigaba` block"

end SigabaNeo.DSL.Surface
