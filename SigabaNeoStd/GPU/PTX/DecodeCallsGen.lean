import SigabaNeoStd.GPU.PTX.DecodeGen
import SigabaNeoStd.GPU.PTX.DecodeCallsParse
import SigabaNeoStd.GPU.PTX.DecodeCallsRead
import SigabaNeoStd.GPU.PTX.DecodeCallsTop

/-! # Generator of `decodeEntry` certificates for entries that call device functions

The generator simulates the original decoder and writes ordinary Lean
definitions and theorems. Lean elaborates and kernel-checks its output, so
neither the generator nor its simulation is trusted. A module function is
certified once for parsing and once per call site for reading, since Lachesis
reads each call in place against the registers and blocks of that site. -/

namespace PtxSym.Calls

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front PtxSym.Normalize

/-- Derived `Repr` prints placeholders for the proofs inside an IEEE format. -/
private def code {α : Type} [Repr α] (v : α) : String :=
  let flat := fun (fmt : Float.Fmt) => (repr fmt).pretty 1000000
  let text := (repr v).pretty 1000000
  (text.replace (flat Float.f32) "Lachesis.Float.f32").replace (flat Float.f64) "Lachesis.Float.f64"

/-- The same tree as `PtxSym.reprIndex` prints. -/
def buildIndex (fr : Frame) : Index :=
  if _h : fr.length ≤ 4 then .leaf fr else
  let l := fr.take (fr.length / 2)
  let r := fr.drop (fr.length / 2)
  let leftMax := l.foldl (fun k x => max k (fingerprint x.1)) 0
  .fork (if r.all (fun x => leftMax < fingerprint x.1) then some leftMax else none)
    (buildIndex l) (buildIndex r)
termination_by fr.length
decreasing_by all_goals simp; omega

/-- A body's tokens between its braces, grouped as the parser lemmas consume them. -/
inductive Seg
  | brace (opening : Bool)
  | decl (w : String) (toks : List Tok) (d : Decl)
  | simple (sc : List SimpleBodyTok) (items : List BItem) (call : Bool)

private def nextSimple (ts : List Tok) : IO (SimpleBodyTok × List Tok) := do
  match ts with
  | .word ".pragma" :: .str s :: .punct ';' :: rest => return (.pragma s, rest)
  | .word w :: rest =>
    if w.endsWith ":" && !w.endsWith "::" then return (.label w, rest)
  | _ => pure ()
  let (s, .punct ';' :: rest) := ts.span (· != .punct ';')
    | throw (IO.userError "missing semicolon in statement")
  return (.stmt s, rest)

private def flush (segs : Array Seg) (current : Array SimpleBodyTok) (call : Bool) : IO (Array Seg) := do
  if current.isEmpty then return segs
  let some its := parseSimpleBodyChunk current.toList
    | throw (IO.userError "parseSimpleBodyChunk failed")
  return segs.push (.simple current.toList its call)

/-- Split a body up to the `}` that closes it. A call statement gets a checkpoint of its own. -/
def splitBody (chunkSize : ℕ) (ts : List Tok) : IO (List Seg × List Tok) := do
  let mut remaining := ts
  let mut depth := 0
  let mut segs : Array Seg := #[]
  let mut current : Array SimpleBodyTok := #[]
  for _ in [:ts.length + 1] do
    match remaining with
    | .punct '{' :: rest =>
      segs ← flush segs current false
      current := #[]
      segs := segs.push (.brace true)
      depth := depth + 1
      remaining := rest
      continue
    | .punct '}' :: rest =>
      segs ← flush segs current false
      current := #[]
      if depth == 0 then return (segs.toList, rest)
      segs := segs.push (.brace false)
      depth := depth - 1
      remaining := rest
      continue
    | .word w :: tail =>
      if w.startsWith "." && w != ".pragma" then
        if !([".reg", ".shared", ".local", ".param"].contains w) then
          throw (IO.userError s!"unsupported body directive {w}")
        let (s, .punct ';' :: rest) := tail.span (· != .punct ';')
          | throw (IO.userError "missing semicolon in declaration")
        let declToks := s ++ [.punct ';']
        let .ok (dc, []) := declStmt (.word w :: declToks)
          | throw (IO.userError s!"declStmt failed on {w}")
        segs ← flush segs current false
        current := #[]
        segs := segs.push (.decl w declToks dc)
        remaining := rest
        continue
    | _ => pure ()
    let (item, rest) ← nextSimple remaining
    remaining := rest
    let call := match item with
      | .stmt s => ((Stmt.of s).bind callOf).isSome
      | _ => false
    if call then
      segs ← flush segs current false
      current := #[]
      segs ← flush segs #[item] true
    else
      current := current.push item
      if current.size >= chunkSize then
        segs ← flush segs current false
        current := #[]
  throw (IO.userError "missing closing brace in PTX body")

/-- An entry or a device function with a body. -/
structure Fn where
  name : String
  segs : List Seg
  body : List BItem
  /-- The number of tokens from the first token of the body to the end of the module. -/
  fuel : ℕ

instance : Inhabited Fn := ⟨⟨"", [], [], 0⟩⟩

inductive Item
  | proto (nm : String) (retToks parToks : List Tok) (rets ps : List Decl)
  | shared (p : String × Option ℕ) (d : Decl)
  | entry (nm : String) (paramToks dirToks : List Tok) (ps : List Decl) (dirs : List PTX.EntryDir) (fn : ℕ)
  | func (nm : String) (retToks parToks : List Tok) (rets ps : List Decl) (fn : ℕ)

/-- The items a body is read in: a run of braces and declarations, a run of
ordinary statements and labels, or one call of a module function. -/
inductive RSeg
  | ctl (name : String) (items : List BItem)
  | chunk (name : String) (items : List BItem)
  | call (name stmt : String) (st : Stmt)

def RSeg.name : RSeg → String
  | .ctl n _ | .chunk n _ | .call n _ _ => n

def readSegs (fp : String) (funcs : List (String × Func)) (segs : List Seg) : List RSeg := Id.run do
  let mut out : Array RSeg := #[]
  let mut run : Array BItem := #[]
  let mut first := 0
  for (seg, p) in segs.zipIdx do
    match seg with
    | .brace o =>
      if run.isEmpty then first := p
      run := run.push (if o then .open else .close)
    | .decl _ _ d =>
      if run.isEmpty then first := p
      run := run.push (.decl d)
    | .simple _ items call =>
      if !run.isEmpty then
        out := out.push (.ctl s!"{fp}_r{first}" run.toList)
        run := #[]
      match call, items with
      | true, [.stmt st] =>
        if (callee funcs st).isSome then out := out.push (.call s!"{fp}_g{p}" s!"{fp}_call{p}" st)
        else out := out.push (.chunk s!"{fp}_g{p}" items)
      | _, _ => if !items.isEmpty then out := out.push (.chunk s!"{fp}_g{p}" items)
  if !run.isEmpty then out := out.push (.ctl s!"{fp}_r{first}" run.toList)
  return out.toList

structure Sink where
  defs : String := ""
  parse : String := ""
  steps : Array (ℕ × String) := #[]
  glue : String := ""
  inst : ℕ := 0
  trees : List (String × String) := []

abbrev Gen := StateT Sink IO

private def addDef (s : String) : Gen Unit := modify fun o => { o with defs := o.defs ++ s }
private def addParse (s : String) : Gen Unit := modify fun o => { o with parse := o.parse ++ s }
private def addGlue (s : String) : Gen Unit := modify fun o => { o with glue := o.glue ++ s }
private def addStep (w : ℕ) (s : String) : Gen Unit := modify fun o => { o with steps := o.steps.push (w, s) }

/-- One search tree per distinct frame, with its check. -/
def treeOf (P : String) (fr : Frame) : Gen String := do
  let key := reprIndex fr
  let o ← get
  match o.trees.lookup key with
  | some n => pure n
  | none =>
    let n := s!"{P}_t{o.trees.length}"
    set { o with
      trees := (key, n) :: o.trees
      defs := o.defs ++ s!"noncomputable def {n} : Normalize.Index := {key}\n"
      parse := o.parse ++ s!"theorem {n}_ok : Normalize.Index.check 0 (2^1024) {n} = true := by ptx_refl\n" }
    pure n

structure Cx where
  P : String
  fns : Array Fn
  rsegs : Array (List RSeg)
  funcs : List (String × Func)
  E0 : Names
  V : Vars
  rc : Bool
  modFrame : Frame

private def stateText (P : String) (s : DState) : String :=
  let w := s.warned
  s!"DState.mk ({P}_registers.take {s.regs.length}) (Warned.mk {w.unfused} {w.uni} {w.guardedUni}) ({repr s.carry})"

private def ctlText (trees : List String) (k : Ctl) : String :=
  let frames := ", ".intercalate (trees.map fun t => s!"Normalize.Index.frame {t}")
  s!"([{frames}], {repr k.2.1}, {k.2.2.1}, {k.2.2.2.1}, {repr k.2.2.2.2})"

private def indexedText (trees : List String) : String :=
  trees.foldr (fun t rest => s!"(Calls.indexed_cons {t}_ok {rest})") "Calls.indexed_nil"

/-- Certify one reading of the body of function `F`: the entry's, or a call's. It gives
the instance's prefix, the names of its last state and scope, what `readBody` returns
and the last state. -/
partial def genInst (cx : Cx) (F : ℕ) (inside : List String) (fuel top : ℕ) (k0 : Ctl) (s0 : DState) :
    Gen (String × String × String × (Body × List ℕ × ℕ × ℕ × List String) × DState) := do
  let id := (← get).inst
  modify fun o => { o with inst := id + 1 }
  let P := cx.P
  let I := s!"{P}_i{id}"
  let fp := s!"{P}_f{F}"
  let cS := s!"\{ funcs := {P}_funcs, readsCarry := {cx.rc}, inside := {repr inside}, module := {P}_modFrame }"
  let common := s!"(E0 := {P}_E0) (V := {P}_V) (C := {cS})"
  let stepS := s!"(Calls.step {P}_E0 {P}_V {cS} {fuel} {top})"
  let names0 ← k0.1.mapM (treeOf P)
  addDef s!"noncomputable def {I}_k0 : Calls.Ctl := {ctlText names0 k0}\n"
  addDef s!"noncomputable def {I}_s0 : DState := {stateText P s0}\n"
  let mut k := k0
  let mut s := s0
  let mut o : Emit := start
  let mut trees := names0
  let mut kN := s!"{I}_k0"
  let mut oN := "Calls.start"
  let mut sN := s!"{I}_s0"
  let mut pcN := "Calls.count_start"
  let mut chunks : Array String := #[]
  let mut links : Array (String × String × String × String × String × String × String × String) := #[]
  let mut j := 0
  for seg in cx.rsegs[F]! do
    let pc := count o
    let (kN', oN', sN') := (s!"{I}_k{j + 1}", s!"{I}_o{j + 1}", s!"{I}_s{j + 1}")
    let statement := fun (k' o' : String) =>
      s!"theorem {I}_st{j} : (runChunkDM {stepS} {seg.name} (Calls.pack {kN} {oN})).run {sN} = " ++
      s!".ok (some (Calls.pack {k'} {o'}), {sN'}) := by\n"
    match seg with
    | .ctl name items =>
      let .ok (some k', s') := (ctls cx.V items k).run s
        | throw (IO.userError s!"{I}: declarations {name} not read")
      let tn ← k'.1.mapM (treeOf P)
      addDef s!"noncomputable def {kN'} : Calls.Ctl := {ctlText tn k'}\n"
      addDef s!"noncomputable def {sN'} : DState := {stateText P s'}\n"
      addStep (items.length * (s'.regs.length + 64)) <| statement kN' oN ++
        s!"  calls_exact (Calls.ctls_sound {common} (fuel := {fuel}) (top := {top}) (k := {kN}) (k' := {kN'}) " ++
        s!"(s := {sN}) (s' := {sN'}) {name} {oN} (by ptx_refl))\n"
      links := links.push (name, kN, oN, sN, kN', oN, sN', s!"{I}_st{j}")
      k := k'; s := s'; trees := tn; kN := kN'; sN := sN'
    | .chunk name items =>
      let ts := k.1.map buildIndex
      let .ok (some c, s') := (readChunk cx.E0 cx.funcs ts k.2.1 top pc items {}).run s
        | throw (IO.userError s!"{I}: statements {name} not read")
      let cN := s!"{I}_c{j + 1}"
      addDef s!"noncomputable def {cN} : Calls.Chunk :=\n  ⟨{repr c.lits},\n{indentRepr (code c.code)},\n   {repr c.labels}, [], []⟩\n"
      addDef s!"noncomputable def {oN'} : Calls.Emit := Calls.extend {oN} {cN}\n"
      addDef s!"noncomputable def {sN'} : DState := {stateText P s'}\n"
      addParse s!"theorem {I}_pc{j + 1} : Calls.count {oN'} = {pc + c.code.size} := by\n  rw [{oN'}, Calls.count_extend, {pcN}]\n  ptx_refl\n"
      addStep (items.length * (s'.regs.length + 64)) <| statement kN oN' ++
        s!"  calls_exact (Calls.chunk_sound {common} (fuel := {fuel}) (top := {top}) (k := {kN}) (o := {oN}) " ++
        s!"(trees := [{", ".intercalate trees}]) (blocks := {repr k.2.1}) (base := {pc}) (c := {cN}) " ++
        s!"(s := {sN}) (s' := {sN'}) {indexedText trees} rfl {pcN} {name} (by ptx_refl))\n"
      links := links.push (name, kN, oN, sN, kN, oN', sN', s!"{I}_st{j}")
      o := extend o c; s := s'; oN := oN'; sN := sN'; pcN := s!"{I}_pc{j + 1}"
      chunks := chunks.push cN
    | .call name stN st =>
      let some (uni, rets, f, cargs, Fd) := callee cx.funcs st
        | throw (IO.userError s!"{I}: {name} is no call of a module function")
      if inside.contains f || fuel == 0 then throw (IO.userError s!"{I}: a recursive call of {f}")
      if st.guard.isSome then throw (IO.userError s!"{I}: a guarded call of {f}")
      let some fi := cx.fns.findIdx? (·.name == f) | throw (IO.userError s!"{I}: {f} has no body")
      let ts := k.1.map buildIndex
      let E : Names := { name := resolve ts, sreg := cx.E0.sreg, guarded := cx.E0.guarded }
      let .ok ((fr, pre, post, n1), s1) := (callFrame E Fd rets cargs k.2.2.2.1).run s
        | throw (IO.userError s!"{I}: the frame of the call {name} not read")
      let nb := k.2.2.1
      let (J, sEndN, kEndN, (b, ls, n2, nb', rest), s2) ←
        genInst cx fi (f :: inside) (fuel - 1) nb ([[], fr, cx.modFrame], [nb], nb + 1, n1, k.2.2.2.2) s1
      let .ok (clobber, s3) := (clobberOf cx.rc).run s2
        | throw (IO.userError s!"{I}: the carry register of {name} not read")
      let c := callChunk pc nb clobber pre post b ls
      let k' : Ctl := (k.1, k.2.1, nb', n2, rest)
      let cN := s!"{I}_c{j + 1}"
      addDef s!"noncomputable def {cN} : Calls.Chunk :=\n  Calls.callChunk {pc} {nb} {code clobber} {code pre} {code post} {J}_fb {repr ls}\n"
      addDef s!"noncomputable def {oN'} : Calls.Emit := Calls.extend {oN} {cN}\n"
      addDef s!"noncomputable def {kN'} : Calls.Ctl := {ctlText trees k'}\n"
      addDef s!"noncomputable def {sN'} : DState := {stateText P s3}\n"
      addParse s!"theorem {I}_pc{j + 1} : Calls.count {oN'} = {pc + c.code.size} := by\n  rw [{oN'}, Calls.count_extend, {pcN}]\n  ptx_refl\n"
      addGlue <| statement kN' oN' ++
        s!"  calls_exact (Calls.call_sound {common} (fuel' := {fuel - 1}) (top := {top}) (st := {stN}) " ++
        s!"(k := {kN}) (o := {oN}) (trees := [{", ".intercalate trees}]) (base := {pc}) (uni := {uni}) " ++
        s!"(rets := {repr rets}) (args := {repr cargs}) (f := {repr f}) (F := {P}_fn{fi}) " ++
        s!"(s0 := {sN}) (s1 := {J}_s0) (s2 := {sEndN}) (s3 := {sN'}) (fr := {reprFrame fr}) " ++
        s!"(pre := {code pre}) (post := {code post}) (n1 := {n1}) (n2 := {n2}) (nb' := {nb'}) " ++
        s!"(b := {J}_fb) (ls := {repr ls}) (rest := {repr rest}) (fr' := List.headD {kEndN}.1 []) " ++
        s!"(clobber := {code clobber})\n    {indexedText trees} {pcN} (by ptx_refl) (by ptx_refl) (by ptx_refl) " ++
        s!"(by ptx_refl)\n    (by calls_exact {J}_read) (by ptx_refl))\n"
      links := links.push (name, kN, oN, sN, kN', oN', sN', s!"{I}_st{j}")
      o := extend o c; k := k'; s := s3; kN := kN'; oN := oN'; sN := sN'; pcN := s!"{I}_pc{j + 1}"
      chunks := chunks.push cN
    j := j + 1
  let (fb, lits, n2, nb', rest, _) := finish top (pack k o)
  addDef s!"noncomputable def {I}_fb : Body :=\n{indentRepr (reprBody fb)}\n"
  let result := s!"({I}_fb, {repr lits}, {n2}, {nb'}, {repr rest}, List.headD {kN}.1 [])"
  let mut loop := s!"theorem {I}_loop : (forIn {fp}_body (Calls.pack {I}_k0 Calls.start) {stepS}).run {I}_s0 = " ++
    s!".ok (Calls.pack {kN} {oN}, {sN}) := by\n  unfold {fp}_body\n"
  for (name, ka, oa, sa, kb, ob, sb, thm) in links do
    loop := loop ++ s!"  refine list_forIn_append_dm _ {name} _ (Calls.pack {ka} {oa}) (Calls.pack {kb} {ob}) " ++
      s!"(Calls.pack {kN} {oN}) {sa} {sb} {sN} {thm} ?_\n"
  addGlue (loop ++ "  exact list_forIn_nil_dm _ _ _\n")
  addGlue <| s!"theorem {I}_fin : Calls.finish {top} (Calls.pack {kN} {oN}) = {result} := by\n" ++
    s!"  rw [Calls.join_eq (last := {oN}) Calls.start [{", ".intercalate chunks.toList}] rfl]\n" ++
    "  unfold Calls.finish\n  rewrite [Normalize.map_eq]\n  ptx_refl\n"
  let frames := ", ".intercalate (names0.map fun t => s!"Normalize.Index.frame {t}")
  addGlue <| s!"theorem {I}_read : (readBody {P}_E0 {P}_V [{frames}] {k0.2.2.2.1} {repr k0.2.2.2.2} {fp}_body " ++
    s!"{k0.2.2.1} {cS} {fuel} {top}).run {I}_s0 = .ok ({result}, {sN}) := by\n" ++
    s!"  rw [← {I}_fin]\n  exact Calls.readBody_run {I}_loop\n"
  return (I, sN, kN, (fb, lits, n2, nb', rest), s)

private def toksText (ts : List Tok) : String :=
  "[" ++ ", ".intercalate (ts.map reprTok) ++ "]"

/-- The names of the functions `Lachesis.Front.reachable` gives, in its order. -/
private def reachNames (fs : List (String × Func)) (items : List BItem) : List String :=
  go fs.length (reachable.callees items) []
where
  go : ℕ → List String → List String → List String
    | 0, _, acc => acc
    | k + 1, todo, acc =>
      let new := fs.filter fun (f, _) => todo.contains f && !acc.contains f
      if new.isEmpty then acc else go k (new.flatMap fun (_, F) => reachable.callees F.body) (acc ++ new.map (·.1))

/-- Generate the checked equalities joining the bytes of a module with device
functions to the lowered instructions of its entry. `part` selects what is
written: `all`, the definitions (`defs`), the parsing and layout (`parse`),
a numbered shard of the reading steps, or the composition (`final`). -/
def certificate (textName artExpr P : String) (art : Artifact) (chunkSize : ℕ := 16)
    (part : String := "all") (parts : ℕ := 1) : IO String := do
  let some text := String.fromUTF8? art.payload | throw (IO.userError "bad utf8")
  let some ts := lex text | throw (IO.userError "bad lex")
  let .word ".version" :: .word ver :: .word ".target" :: ts0 := ts
    | throw (IO.userError "bad header")
  let .ok ts1 := targetsOf ts0 | throw (IO.userError "bad targets")
  let .word ".address_size" :: .word "64" :: tail := ts1
    | throw (IO.userError "bad address size")
  let .ok kdec := decodeKernelText text (some art.symbol) | throw (IO.userError "bad decode")
  -- The module items.
  let mut rest := tail
  let mut items : Array Item := #[]
  let mut fns : Array Fn := #[]
  for _ in [:tail.length] do
    match rest with
    | [] => break
    | .word ".func" :: .punct '(' :: r =>
      let .ok (rets, r1) := paramsOf r | throw (IO.userError "bad return parameters")
      let retToks := r.take (r.length - r1.length)
      let .word nm :: .punct '(' :: r2 := r1 | throw (IO.userError "bad function name")
      let .ok (ps, r3) := paramsOf r2 | throw (IO.userError "bad function parameters")
      let parToks := r2.take (r2.length - r3.length)
      match r3 with
      | .punct ';' :: r4 =>
        items := items.push (.proto nm retToks parToks rets ps)
        rest := r4
      | .punct '{' :: r4 =>
        let (segs, r5) ← splitBody chunkSize r4
        let body := segs.flatMap fun
          | .brace o => [if o then BItem.open else .close]
          | .decl _ _ d => [.decl d]
          | .simple _ its _ => its
        items := items.push (.func nm retToks parToks rets ps fns.size)
        fns := fns.push ⟨nm, segs, body, r4.length⟩
        rest := r5
      | _ => throw (IO.userError s!".func {nm}: a body or ; expected")
    | .word ".visible" :: .word ".entry" :: .word nm :: .punct '(' :: afterParen =>
      let (paramToks, restBrace) := afterParen.span (· != .punct '{')
      let .punct '{' :: bodyToks := restBrace | throw (IO.userError "missing {")
      let .ok (ps, dirToks) := paramsOf paramToks | throw (IO.userError "bad params")
      let .ok (dirs, []) := dirsOf dirToks | throw (IO.userError "bad directives")
      let (segs, r5) ← splitBody chunkSize bodyToks
      let body := segs.flatMap fun
        | .brace o => [if o then BItem.open else .close]
        | .decl _ _ d => [.decl d]
        | .simple _ its _ => its
      items := items.push (.entry nm paramToks dirToks ps dirs fns.size)
      fns := fns.push ⟨nm, segs, body, bodyToks.length⟩
      rest := r5
    | .word ".extern" :: _ | .word ".shared" :: _ =>
      let .ok (d, r) := declStmt rest | throw (IO.userError "bad shared declaration")
      let [item] := d.items | throw (IO.userError "expected one shared array")
      let [size] := item.dims | throw (IO.userError "expected a one-dimensional array")
      if sharedPrefix (item.name, size) != rest.take (rest.length - r.length) then
        throw (IO.userError s!"unsupported declaration of {item.name}")
      items := items.push (.shared (item.name, size) d)
      rest := r
    | _ => throw (IO.userError "unsupported module item")
  let entries := items.toList.filterMap fun | .entry nm pt dt ps dirs fn => some (nm, pt, dt, ps, dirs, fn) | _ => none
  let [(nm, _, _, ps, dirs, entryFn)] := entries | throw (IO.userError "expected one entry")
  let funcs : List (String × Func) := items.toList.filterMap fun
    | .func f _ _ rets fps fn => some (f, ⟨rets, fps, fns[fn]!.body⟩) | _ => none
  let funcNames := items.toList.filterMap fun | .func _ _ _ _ _ fn => some s!"{P}_fn{fn}" | _ => none
  let ds := items.toList.filterMap fun | .shared _ d => some d | _ => none
  let dsNames := items.toList.zipIdx.filterMap fun | (.shared _ _, i) => some s!"{P}_md{i}" | _ => none
  let body := fns[entryFn]!.body
  let fp0 := s!"{P}_f{entryFn}"
  let called := reachable funcs body
  let calledNames := (reachNames funcs body).filterMap fun f =>
    (fns.findIdx? (·.name == f)).map fun i => s!"{P}_fn{i}"
  if calledNames.length != called.length then throw (IO.userError "reachable functions not named")
  let calls := called.flatMap (·.body)
  let stmts := (body ++ calls).filterMap fun | .stmt s => some s | _ => none
  let rc := !funcs.isEmpty && stmts.any fun s => ["addc", "subc", "madc"].contains (s.op.headD "")
  let modDecls := ds.filter (·.space != "const")
  let locals := inlineVars funcs funcs.length body
  let .ok (texts, decls) := varsOf (modDecls ++ ps ++ locals) | throw (IO.userError "varsOf failed")
  let formals := called.flatMap fun f => (f.rets ++ f.ps).flatMap (·.items.map (·.name))
  let .ok named := namedOf texts decls (nm :: formals) (body ++ calls) | throw (IO.userError "namedOf failed")
  let .ok layout := PTX.buildLayout (decls.drop modDecls.length ++ decls.take modDecls.length) named
    | throw (IO.userError "buildLayout failed")
  let names := apart texts
  let .ok V := Vars.of names layout | throw (IO.userError "Vars.of failed")
  let used := launchedUsedOf (body ++ calls)
  let base := (modDecls.map (·.items.length)).sum
  let modFrame := frameOf V texts names (List.range base)
  let frames0 : List Frame := [[], frameOf V texts names (List.range' base ps.length), modFrame]
  let localNames := names.toList.drop (base + ps.length)
  let .ok least := (PTX.checkLaunchDirectives dirs
      { grid := (1, 1, 1), block := (1, 1, 1), cluster := some (1, 1, 1) })
    | throw (IO.userError "the directives admit no least launch")
  let E0 : Names := { name := fun _ => none, sreg := gridSlot used }
  let rsegs := fns.mapIdx fun i fn => readSegs s!"{P}_f{i}" funcs fn.segs
  let cx : Cx := { P, fns, rsegs, funcs, E0, V, rc, modFrame }
  let ((_, sEndN, kEndN, (fb, lits, n2, nb', vns'), sEnd), sink) ←
    (genInst cx entryFn [] funcs.length 0 (frames0, [0], 1, used.length, localNames) (gridRegs used)).run {}
  -- The reading steps, by weight.
  let total := sink.steps.foldl (fun t p => t + p.1) 0 + 1
  let shardOf := Id.run do
    let mut acc := 0
    let mut where_ : Array ℕ := #[]
    for (w, _) in sink.steps do
      where_ := where_.push (acc * parts / total)
      acc := acc + w
    return where_
  let stepsOf := fun (shard : Option ℕ) => String.join <| (sink.steps.toList.zip shardOf.toList).filterMap fun ((_, t), i) =>
    if shard.all (· == i) then some t else none
  if let some shard := part.toNat? then
    return stepsOf (some shard)
  let .ok (_, labelsOut) := codeOf [fb] | throw (IO.userError "codeOf simulation failed")
  let vText := s!"(Vars.mk [{String.intercalate ", " (V.vars.map reprVar)}])"
  let w := kdec.warned
  let warned := if w.unfused + w.uni + w.guardedUni == 0 then "{}" else
    s!"Warned.mk {w.unfused} {w.uni} {w.guardedUni}"
  let n := items.size
  -- Definitions.
  let mut defs := ""
  defs := defs ++ s!"def {P}_kernel : KDecoded :=\n  ⟨{code kdec.body},\n   {repr kdec.sregs},\n   {vText},\n   {repr kdec.ext}, {repr kdec.dirs}, false, false, {warned}⟩\n\n"
  defs := defs ++ s!"def {P}_text : String := {textName}\n"
  defs := defs ++ s!"noncomputable def {P}_chars : List Char := {repr text.toList}\n"
  defs := defs ++ s!"noncomputable def {P}_V : Vars := {vText}\n"
  defs := defs ++ s!"noncomputable def {P}_E0 : Names := \{ name := fun _ => none, sreg := gridSlot {repr used} }\n"
  defs := defs ++ s!"noncomputable def {P}_modFrame : Frame := {reprFrame modFrame}\n"
  defs := defs ++ s!"noncomputable def {P}_localNames : List String := {repr localNames}\n"
  defs := defs ++ s!"noncomputable def {P}_registers : List (Option ℕ) := {repr sEnd.regs}\n"
  for (fn, F) in fns.toList.zipIdx do
    let fp := s!"{P}_f{F}"
    for (seg, p) in fn.segs.zipIdx do
      match seg with
      | .brace _ => pure ()
      | .decl _ toks d =>
        defs := defs ++ s!"noncomputable def {fp}_dt{p} : List Tok := {toksText toks}\n"
        defs := defs ++ s!"noncomputable def {fp}_d{p} : Decl :=\n{indentRepr (toString (repr d))}\n"
      | .simple sc its _ =>
        defs := defs ++ s!"noncomputable def {fp}_sc{p} : List SimpleBodyTok :=\n  [" ++
          String.intercalate ",\n   " (sc.map reprSimpleBodyTok) ++ "]\n"
        match rsegs[F]!.find? (·.name == s!"{fp}_g{p}") with
        | some (.call _ stN st) =>
          defs := defs ++ s!"noncomputable def {stN} : Stmt :=\n{indentRepr (toString (repr st))}\n"
          defs := defs ++ s!"noncomputable def {fp}_g{p} : List BItem := [BItem.stmt {stN}]\n"
        | _ => defs := defs ++ s!"noncomputable def {fp}_g{p} : List BItem :=\n{indentRepr (toString (repr its))}\n"
    for seg in rsegs[F]! do
      if let .ctl name its := seg then
        let run := its.zipIdx.map fun (it, q) =>
          match it with
          | .open => "BItem.open"
          | .close => "BItem.close"
          | _ => s!"BItem.decl {fp}_d{(name.drop (fp.length + 2)).toString.toNat! + q}"
        defs := defs ++ s!"noncomputable def {name} : List BItem := [{", ".intercalate run}]\n"
    let mut itemsC := "([] : List BItem)"
    for (seg, p) in fn.segs.zipIdx.reverse do
      itemsC := match seg with
        | .brace true => s!"(BItem.open :: {itemsC})"
        | .brace false => s!"(BItem.close :: {itemsC})"
        | .decl .. => s!"(BItem.decl {fp}_d{p} :: {itemsC})"
        | .simple .. => s!"({fp}_g{p} ++ {itemsC})"
    defs := defs ++ s!"noncomputable def {fp}_items : List BItem := {itemsC}\n"
    let bodyText := rsegs[F]!.foldr (fun seg acc => s!"({seg.name} ++ {acc})") "([] : List BItem)"
    defs := defs ++ s!"noncomputable def {fp}_body : List BItem := {bodyText}\n"
  -- Tokens, last item first, since each body ends with the module's remaining tokens.
  defs := defs ++ s!"noncomputable def {P}_m{n} : List Tok := []\n"
  for (item, i) in items.toList.zipIdx.reverse do
    let bodyToks := fun (F : ℕ) => Id.run do
      let fp := s!"{P}_f{F}"
      let mut acc := s!"(.punct '}' :: {P}_m{i + 1})"
      for (seg, p) in fns[F]!.segs.zipIdx.reverse do
        acc := match (seg : Seg) with
          | .brace true => "(.punct '{' :: " ++ acc ++ ")"
          | .brace false => "(.punct '}' :: " ++ acc ++ ")"
          | .decl w .. => s!"(.word {repr w} :: ({fp}_dt{p} ++ {acc}))"
          | .simple .. => s!"({fp}_sc{p}.flatMap SimpleBodyTok.toks ++ {acc})"
      return s!"noncomputable def {fp}_toks : List Tok := {acc}\n"
    match item with
    | .proto f retToks parToks rets fps =>
      defs := defs ++ s!"noncomputable def {P}_q{i}r : List Tok := {toksText retToks}\n"
      defs := defs ++ s!"noncomputable def {P}_q{i}p : List Tok := {toksText parToks}\n"
      defs := defs ++ s!"noncomputable def {P}_q{i}rets : List Decl :=\n{indentRepr (toString (repr rets))}\n"
      defs := defs ++ s!"noncomputable def {P}_q{i}ps : List Decl :=\n{indentRepr (toString (repr fps))}\n"
      defs := defs ++ s!"noncomputable def {P}_m{i} : List Tok := .word \".func\" :: .punct '(' :: ({P}_q{i}r ++ .word {repr f} :: .punct '(' :: ({P}_q{i}p ++ .punct ';' :: {P}_m{i + 1}))\n"
    | .shared p d =>
      defs := defs ++ s!"noncomputable def {P}_md{i} : Decl :=\n{indentRepr (toString (repr d))}\n"
      defs := defs ++ s!"noncomputable def {P}_m{i} : List Tok := sharedPrefix {repr p} ++ {P}_m{i + 1}\n"
    | .entry f pt _ eps _ F =>
      defs := defs ++ bodyToks F
      defs := defs ++ s!"noncomputable def {P}_paramToks : List Tok := {toksText pt}\n"
      defs := defs ++ s!"noncomputable def {P}_ps : List Decl :=\n{indentRepr (toString (repr eps))}\n"
      defs := defs ++ s!"noncomputable def {P}_m{i} : List Tok := .word \".visible\" :: .word \".entry\" :: .word {repr f} :: .punct '(' :: ({P}_paramToks ++ .punct '\{' :: {P}_f{F}_toks)\n"
    | .func f retToks parToks rets fps F =>
      let fp := s!"{P}_f{F}"
      defs := defs ++ bodyToks F
      defs := defs ++ s!"noncomputable def {fp}_retToks : List Tok := {toksText retToks}\n"
      defs := defs ++ s!"noncomputable def {fp}_parToks : List Tok := {toksText parToks}\n"
      defs := defs ++ s!"noncomputable def {fp}_rets : List Decl :=\n{indentRepr (toString (repr rets))}\n"
      defs := defs ++ s!"noncomputable def {fp}_ps : List Decl :=\n{indentRepr (toString (repr fps))}\n"
      defs := defs ++ s!"noncomputable def {P}_fn{F} : Func := ⟨{fp}_rets, {fp}_ps, {fp}_body⟩\n"
      defs := defs ++ s!"noncomputable def {P}_m{i} : List Tok := .word \".func\" :: .punct '(' :: ({fp}_retToks ++ .word {repr f} :: .punct '(' :: ({fp}_parToks ++ .punct '\{' :: {fp}_toks))\n"
  let targetToks := toksText (ts0.take (ts0.length - ts1.length))
  defs := defs ++ s!"noncomputable def {P}_ts1 : List Tok := .word \".address_size\" :: .word \"64\" :: {P}_m0\n"
  defs := defs ++ s!"noncomputable def {P}_ts0 : List Tok := {targetToks} ++ {P}_ts1\n"
  let topsText := items.toList.zipIdx.filterMap fun
    | (.proto .., _) => none
    | (.shared .., i) => some s!"Top.decl {P}_md{i}"
    | (.entry f _ _ _ eds F, _) => some s!"Top.entry {repr f} {P}_ps {repr eds} {P}_f{F}_body"
    | (.func f _ _ _ _ F, _) => some s!"Top.func {repr f} {P}_fn{F}"
  defs := defs ++ s!"noncomputable def {P}_topsList : List Top := [{", ".intercalate ("Top.addressSize 64" :: topsText)}]\n"
  defs := defs ++ s!"noncomputable def {P}_funcs : List (String × Func) := [" ++
    ", ".intercalate ((funcs.map (·.1)).zip funcNames |>.map fun (f, d) => s!"({repr f}, {d})") ++ "]\n"
  defs := defs ++ s!"noncomputable def {P}_called : List Func := [{", ".intercalate calledNames}]\n"
  defs := defs ++ s!"noncomputable def {P}_calls : List BItem := {P}_called.flatMap (·.body)\n"
  defs := defs ++ s!"noncomputable def {P}_ds : List Decl := [{", ".intercalate dsNames}]\n"
  defs := defs ++ s!"noncomputable def {P}_modDecls : List Decl := [{", ".intercalate dsNames}].filter (·.space != \"const\")\n"
  defs := defs ++ s!"noncomputable def {P}_locals : List Decl :=\n{indentRepr (toString (repr locals))}\n"
  defs := defs ++ s!"noncomputable def {P}_texts : Array String :=\n{indentRepr (toString (repr texts))}\n"
  defs := defs ++ s!"noncomputable def {P}_decls : List PTX.VarDecl :=\n{indentRepr (toString (repr decls))}\n"
  defs := defs ++ s!"noncomputable def {P}_named : List ℕ := {repr named}\n"
  defs := defs ++ s!"noncomputable def {P}_layout : PTX.MemLayout :=\n{indentRepr (toString (repr layout))}\n"
  defs := defs ++ s!"noncomputable def {P}_labelsOut : List ℕ := {repr labelsOut}\n"
  defs := defs ++ sink.defs
  if part == "defs" then return defs
  -- Lexing, parsing and layout.
  let mut out := ""
  let words := (fns.toList.flatMap fun fn => fn.segs.flatMap fun
    | .simple sc _ _ => sc.flatMap spelling | _ => []).eraseDups
  out := out ++ s!"noncomputable def {P}_heads : Normalize.Dictionary :=\n  [" ++
    String.intercalate ",\n   " (words.map reprDescription) ++ "]\n"
  out := out ++ s!"theorem {P}_heads_ok : Normalize.dictionary {repr words} = {P}_heads := by cbv\n"
  out := out ++ s!"theorem {P}_lexed :\n    lex {P}_text = some (.word \".version\" :: .word {repr ver} :: .word \".target\" :: {P}_ts0) := by\n"
  out := out ++ s!"  have eq : {P}_text = String.ofList {P}_chars := by ptx_refl\n  rw [eq, lex, String.toList_ofList]\n  ptx_refl\n"
  out := out ++ s!"theorem {P}_targets : targetsOf {P}_ts0 = .ok {P}_ts1 := by\n  unfold {P}_ts0 {P}_ts1\n"
  out := out ++ s!"  have h : ∀ r, targetsOf ({targetToks} ++ .word \".address_size\" :: r) = .ok (.word \".address_size\" :: r) := by intro r; cbv\n  exact h _\n"
  for (fn, F) in fns.toList.zipIdx do
    let fp := s!"{P}_f{F}"
    let after := (items.toList.zipIdx.findSome? fun
      | (.entry _ _ _ _ _ G, i) | (.func _ _ _ _ _ G, i) => if G == F then some (i + 1) else none
      | _ => none).getD 0
    let mut script := ""
    let mut steps := 1
    let mut fuelText := ""
    for (seg, p) in fn.segs.zipIdx do
      match seg with
      | .brace o =>
        script := script ++ (if o then "  refine Calls.body_open ?_\n" else "  refine Calls.body_shut ?_\n")
        steps := steps + 1
        fuelText := " + 1)" ++ fuelText
      | .decl w dt dc =>
        out := out ++ s!"theorem {fp}_ds{p} : ∀ r, declStmt (.word {repr w} :: {fp}_dt{p} ++ r) = .ok ({fp}_d{p}, r) := by\n"
        let ranged := match dt with
          | [.word _, .word family, .punct '<', .word k, .punct '>', .punct ';'] =>
            if w == ".reg" && Normalize.available family then some (family, k) else none
          | _ => none
        match ranged with
        | some (family, k) =>
          out := out ++ s!"  have eq : Normalize.regDecl {repr dc.ty} (Normalize.items {repr family} {dc.items.length}) = {fp}_d{p} := by ptx_refl\n"
          out := out ++ s!"  intro r\n  rw [← eq]\n  exact Normalize.rangeDecl {repr dc.ty} {repr family} {repr k} {dc.items.length} r (by cbv) (by cbv) (by cbv) (by cbv) (Normalize.available_ok _ _ (by ptx_refl))\n"
        | none => out := out ++ "  intro r; cbv\n"
        let side := if w == ".reg" then "Or.inl rfl" else if w == ".shared" then "Or.inr (Or.inl rfl)"
          else if w == ".local" then "Or.inr (Or.inr (Or.inl rfl))" else "Or.inr (Or.inr (Or.inr rfl))"
        script := script ++ s!"  refine Calls.body_decl ({side}) {fp}_ds{p} ?_\n"
        steps := steps + 1
        fuelText := " + 1)" ++ fuelText
      | .simple sc _ _ =>
        out := out ++ s!"theorem {fp}_bo{p} : parseSimpleBodyChunk {fp}_sc{p} = some {fp}_g{p} := by\n  rewrite [Normalize.parseChunk_eq {P}_heads_ok]\n  ptx_refl\n"
        script := script ++ s!"  refine Calls.body_simple (by rfl) {fp}_bo{p} ?_\n"
        steps := steps + sc.length
        fuelText := s!" + {fp}_sc{p}.length)" ++ fuelText
    if fn.fuel < steps then throw (IO.userError "not enough fuel")
    let fuelAll := String.join (List.replicate fn.segs.length "(") ++ s!"({fn.fuel - steps} + 1)" ++ fuelText
    out := out ++ s!"theorem {fp}_parsedItems : bodyOf {fp}_toks = .ok ({fp}_items, {P}_m{after}) := by\n"
    out := out ++ s!"  unfold bodyOf\n  have hLen : {fp}_toks.length = {fuelAll} := by ptx_refl\n  rw [hLen]\n"
    out := out ++ s!"  unfold {fp}_toks {fp}_items\n" ++ script ++ s!"  exact Calls.body_close {fn.fuel - steps} _\n"
    out := out ++ s!"theorem {fp}_parsed : bodyOf {fp}_toks = .ok ({fp}_body, {P}_m{after}) := by\n  calls_exact {fp}_parsedItems\n"
  let mut script := ""
  for (item, i) in items.toList.zipIdx do
    script := script ++ s!"  unfold {P}_m{i}\n"
    match item with
    | .proto .. =>
      out := out ++ s!"theorem {P}_q{i}hr : ∀ r, paramsOf ({P}_q{i}r ++ r) = .ok ({P}_q{i}rets, r) := by intro r; cbv\n"
      out := out ++ s!"theorem {P}_q{i}hp : ∀ r, paramsOf ({P}_q{i}p ++ r) = .ok ({P}_q{i}ps, r) := by intro r; cbv\n"
      script := script ++ s!"  refine Calls.tops_proto (Calls.func_proto {P}_q{i}hr (by cbv) {P}_q{i}hp) ?_\n"
    | .shared .. =>
      script := script ++ s!"  refine Calls.tops_shared (d := {P}_md{i}) (by intro r; cbv) ?_\n"
    | .entry _ _ dt _ _ F =>
      out := out ++ s!"theorem {P}_params : ∀ r, paramsOf ({P}_paramToks ++ r) = .ok ({P}_ps, {toksText dt} ++ r) := by intro r; cbv\n"
      script := script ++ s!"  refine Calls.tops_entry (Calls.entry_def {P}_params (by intro r; cbv) {P}_f{F}_parsed) ?_\n"
    | .func _ _ _ _ _ F =>
      let fp := s!"{P}_f{F}"
      out := out ++ s!"theorem {fp}_hr : ∀ r, paramsOf ({fp}_retToks ++ r) = .ok ({fp}_rets, r) := by intro r; cbv\n"
      out := out ++ s!"theorem {fp}_hp : ∀ r, paramsOf ({fp}_parToks ++ r) = .ok ({fp}_ps, r) := by intro r; cbv\n"
      script := script ++ s!"  refine Calls.tops_def (Calls.func_def {fp}_hr (by cbv) {fp}_hp {fp}_parsed) ?_\n"
  if tail.length < n then throw (IO.userError "not enough fuel for the module")
  let fuelAll := String.join (List.replicate (n + 1) "(") ++ s!"{tail.length + 2 - (n + 1)}" ++
    String.join (List.replicate (n + 1) " + 1)")
  out := out ++ s!"theorem {P}_tops : topsOf {P}_ts1 = .ok {P}_topsList := by\n  unfold topsOf\n"
  out := out ++ s!"  have hLen : {P}_ts1.length = {fuelAll} := by ptx_refl\n  rw [hLen]\n  unfold {P}_ts1 {P}_topsList\n"
  out := out ++ "  refine Calls.tops_address ?_\n" ++ script ++ s!"  unfold {P}_m{n}\n  exact Calls.tops_nil _\n"
  let frames := ", ".intercalate (← frames0.mapM fun fr =>
    match sink.trees.lookup (reprIndex fr) with
    | some t => pure s!"Normalize.Index.frame {t}"
    | none => throw (IO.userError "a frame of the entry has no tree"))
  out := out ++ s!"theorem {P}_hVars : varsOf ({P}_modDecls ++ {P}_ps ++ {P}_locals) = .ok ({P}_texts, {P}_decls) := by cbv\n"
  out := out ++ s!"theorem {P}_hNamed : namedOf {P}_texts {P}_decls ({repr nm} :: {repr formals}) ({fp0}_body ++ {P}_calls) = .ok {P}_named := by ptx_refl\n"
  out := out ++ s!"theorem {P}_hLayout : PTX.buildLayout ({P}_decls.drop {P}_modDecls.length ++ {P}_decls.take {P}_modDecls.length) {P}_named = .ok {P}_layout := by cbv\n"
  out := out ++ s!"theorem {P}_hV : Vars.of (apart {P}_texts) {P}_layout = .ok {P}_V := by cbv\n"
  out := out ++ s!"theorem {P}_hModule : frameOf {P}_V {P}_texts (apart {P}_texts) (List.range {base}) = {P}_modFrame := by cbv\n"
  out := out ++ s!"theorem {P}_hFrames : [[], frameOf {P}_V {P}_texts (apart {P}_texts) (List.range' {base} {P}_ps.length), {P}_modFrame] = [{frames}] := by cbv\n"
  out := out ++ sink.parse
  if part == "parse" then return out
  -- The composition.
  let mut fin := sink.glue
  fin := fin ++ s!"theorem {P}_hCode : codeOf [{P}_i0_fb] = .ok ({P}_kernel.body, {P}_labelsOut) := by\n  unfold codeOf\n  rewrite [Normalize.linear_eq]\n  ptx_refl\n"
  fin := fin ++ s!"theorem {P}_hRead : (readBody \{ name := fun _ => none, sreg := gridSlot {repr used} } {P}_V [{frames}] " ++
    s!"(gridRegs {repr used}).regs.length {P}_localNames {fp0}_body 1 " ++
    s!"\{ funcs := {P}_funcs, module := {P}_modFrame, readsCarry := {rc} } {P}_funcs.length).run (gridRegs {repr used}) = " ++
    s!".ok (({P}_i0_fb, {repr lits}, {n2}, {nb'}, {repr vns'}, List.headD {kEndN}.1 []), {sEndN}) := by\n  calls_exact {P}_i0_read\n"
  fin := fin ++ s!"theorem {P}_parsedRaw : decodeKernelText {P}_text (some {repr nm}) = .ok \{ body := {P}_kernel.body, " ++
    s!"sregs := {code used}, V := {P}_V, ext := {code kdec.ext}, dirs := {code dirs}, peers := false, paired := false, " ++
    s!"warned := DState.warned {sEndN} } :=\n" ++
    s!"  Calls.decodeKernelText_of_calls (tops := {P}_topsList) (ps := {P}_ps) (body := {fp0}_body) (calls := {P}_calls) " ++
    s!"(dirs := {repr dirs}) (funcs := {P}_funcs) (called := {P}_called) (ds := {P}_ds) (modDecls := {P}_modDecls) " ++
    s!"(locals := {P}_locals) (formals := {repr formals}) (base := {base}) (rc := {rc}) (least := {repr least}) " ++
    s!"(used := {repr used}) (ext := {repr kdec.ext}) (modFrame := {P}_modFrame) (localNames := {P}_localNames)\n" ++
    s!"    {P}_lexed {P}_targets {P}_tops\n" ++
    "    (by ptx_refl) (by ptx_refl) (by rfl) (by ptx_refl) (by ptx_refl) (by ptx_refl) (by rfl) (by ptx_refl)\n" ++
    "    (by ptx_refl) (by ptx_refl) (by ptx_refl) (by rfl) (by rfl) (by ptx_refl)\n" ++
    "    (by ptx_refl) (by ptx_refl) (by ptx_refl) (by ptx_refl) (by ptx_refl) (by ptx_refl) (by ptx_refl)\n" ++
    s!"    {P}_hVars (by ptx_refl) {P}_hNamed (by cbv) {P}_hLayout {P}_hV (by ptx_refl) (by ptx_refl)\n" ++
    s!"    {P}_hModule {P}_hFrames (by cbv) (by ptx_refl) {P}_hRead {P}_hCode\n"
  fin := fin ++ s!"theorem {P}_parsed : decodeKernelText {P}_text (some {repr art.symbol}) = .ok {P}_kernel := by\n  calls_exact {P}_parsedRaw\n"
  fin := fin ++ s!"theorem {P}_ptx_decoded : decodeEntry {artExpr} = some {P}_kernel :=\n  decodeEntry_of_parse {P}_parsed\n"
  match part with
  | "all" => return defs ++ out ++ stepsOf none ++ fin
  | "final" => return fin
  | _ => throw (IO.userError s!"unknown stage {part}")

end PtxSym.Calls

namespace PtxSym.Calls.Generate

open Lean Elab Command

/-- Elaborate the generated commands one after another. -/
private def elaborate (source : String) : CommandElabM Unit := do
  let input := Parser.mkInputContext source "<generated PTX certificate>"
  let mut cursor : Parser.ModuleParserState := {}
  repeat
    let ctx : Parser.ParserModuleContext := {
      env := ← getEnv
      options := ← getOptions
      currNamespace := ← getCurrNamespace
      openDecls := ← getOpenDecls }
    let (cmd, next, errors) := Parser.parseCommand input ctx cursor {}
    if errors.hasErrors then
      for msg in errors.toList do
        logError (← msg.toString)
      throwError "cannot parse generated PTX certificate"
    if Parser.isTerminalCommand cmd then break
    withReader (fun r => {r with fileMap := input.fileMap, fileName := input.fileName, ref := cmd, cmdPos := cmd.getPos?.getD 0}) (elabCommand cmd)
    cursor := next

/-- Certify the decoding of an entry whose module defines the device functions it
calls. The stages are `all`, or `defs`, `parse`, the shards `0` to `count - 1` and
`final` in separate modules. The entry keeps its original parameters, so the result is
stated for `decodeEntry`. -/
elab "certify_ptx_calls " base:ident " from " text:ident " entry " symbol:str " stage " stageName:str count:num : command => do
  let srcName ← resolveGlobalConstNoOverload text
  let info ← getConstInfo srcName
  let some (.lit (.strVal src)) := info.value?
    | throwErrorAt text "expected a PTX string loaded with include_str"
  let stem := base.getId.toString
  let source ← certificate text.getId.toString (stem ++ "Art") stem
    ⟨symbol.getString, src.toUTF8⟩ (part := stageName.getString) (parts := count.getNat)
  withEnableInfoTree false do
    elaborate source

/-- Write the certificate source to a file for inspection. Nothing is added to the environment. -/
elab "write_ptx_calls " base:ident " from " text:ident " entry " symbol:str " stage " stageName:str count:num " to " path:str : command => do
  let srcName ← resolveGlobalConstNoOverload text
  let info ← getConstInfo srcName
  let some (.lit (.strVal src)) := info.value?
    | throwErrorAt text "expected a PTX string loaded with include_str"
  let stem := base.getId.toString
  let source ← certificate text.getId.toString (stem ++ "Art") stem ⟨symbol.getString, src.toUTF8⟩
    (part := stageName.getString) (parts := count.getNat)
  IO.FS.writeFile path.getString source

end PtxSym.Calls.Generate
