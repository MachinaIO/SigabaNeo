import SigabaNeoStd.GPU.PTX.Entry
import SigabaNeoStd.GPU.PTX.Decode.Registers
import SigabaNeoStd.GPU.PTX.Decode.Tokens
import SigabaNeoStd.GPU.PTX.Decode.Finalize
import SigabaNeoStd.GPU.PTX.Decode.Lines
import Lean.Elab.Command

/-! Generator of chunked `decodePtx` certificates. Lean checks its output, so it is not trusted. -/

namespace PtxSym
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front

def reprTok : Tok → String
  | .word w => s!".word {repr w}"
  | .punct c => s!".punct {repr c}"
  | .str s => s!".str {repr s}"

def reprSimpleBodyTok : SimpleBodyTok → String
  | .pragma s => s!".pragma {repr s}"
  | .label w => s!".label {repr w}"
  | .stmt s => s!".stmt [" ++ String.intercalate ", " (s.map reprTok) ++ "]"

def reprVar (v : Var) : String :=
  s!"Var.mk {repr v.name} ({repr v.space}) {v.base} {v.size} {v.align} {repr v.init}"

/-- Recover the named IEEE formats inside instruction operands as well as
register types. Derived Repr inserts placeholders for the format proofs.
Render on one line so the same format has the same spelling at any depth. -/
private def reprCode {α : Type} [Repr α] (v : α) : String :=
  let flat := fun (fmt : Float.Fmt) => (repr fmt).pretty 1000000
  let text := (repr v).pretty 1000000
  (text.replace (flat Float.f32) "Lachesis.Float.f32").replace (flat Float.f64) "Lachesis.Float.f64"

def reprBind : Bind → String
  | .reg id t => s!"Bind.reg {id} ({reprCode t})"
  | .var v => s!"Bind.var ({reprVar v})"
  | .frame bs => s!"Bind.frame {repr bs}"

def reprFrame (fr : Frame) : String :=
  "[" ++ String.intercalate ", " (fr.map fun (k, b) => s!"({repr k}, {reprBind b})") ++ "]"

def reprFrames (frs : List Frame) : String :=
  "[" ++ String.intercalate ", " (frs.map reprFrame) ++ "]"

local instance : Inhabited DState := ⟨{}⟩

def reprBody (b : Body) : String :=
  s!"Body.mk ({reprCode b.code}) ({repr b.labels}) ({repr b.tables})"

def indentRepr (s : String) : String :=
  "  " ++ s.replace "\n" "\n  "

private def nextSimple (ts : List Tok) : IO (SimpleBodyTok × List Tok) := do
  match ts with
  | .word ".pragma" :: .str s :: .punct ';' :: rest => return (.pragma s, rest)
  | .word w :: rest =>
    if w.endsWith ":" && !w.endsWith "::" then return (.label w, rest)
  | _ => pure ()
  let (s, .punct ';' :: rest) := ts.span (· != .punct ';')
    | throw (IO.userError "missing semicolon in statement")
  return (.stmt s, rest)

/-- Split the leading declarations from complete PTX statements. Each
successful iteration consumes at least one token of its input. -/
def splitBodyStructured (chunkSize : Nat) (ts : List Tok) :
    IO (List (String × List Tok × Decl) × List (List SimpleBodyTok)) := do
  let mut remaining := ts
  let mut decls := #[]
  for _ in [:ts.length] do
    let .word w :: tail := remaining | break
    if !w.startsWith "." || w == ".pragma" || w == ".loc" then break
    let (s, .punct ';' :: rest) := tail.span (· != .punct ';')
      | throw (IO.userError "missing semicolon in declaration")
    let declToks := s ++ [.punct ';']
    let .ok (dc, []) := declStmt (.word w :: declToks)
      | throw (IO.userError s!"declStmt failed on {w}")
    decls := decls.push (w, declToks, dc)
    remaining := rest
  let mut chunks := #[]
  let mut current := #[]
  for _ in [:remaining.length] do
    if let [.punct '}'] := remaining then
      if !current.isEmpty then chunks := chunks.push current.toList
      return (decls.toList, chunks.toList)
    let (item, rest) ← nextSimple remaining
    remaining := rest
    current := current.push item
    if current.size >= chunkSize then
      chunks := chunks.push current.toList
      current := #[]
  throw (IO.userError "missing closing brace in PTX body")

def spelling : SimpleBodyTok → List String
  | .pragma _ => []
  | .label w => [w]
  | .stmt (.punct '@' :: .punct '!' :: .word _ :: .word w :: _)
  | .stmt (.punct '@' :: .word _ :: .word w :: _)
  | .stmt (.word w :: _) => [w]
  | .stmt _ => []

def reprDescription (w : String) : String :=
  let (parts, head, label) := Normalize.describe w
  s!"({repr w}, {repr parts}, {repr head}, {repr label})"
/-- Build a tree in declaration order. At a non-monotone boundary lookup
visits both halves, retaining the first match. -/
def reprIndex (fr : Frame) : String :=
  if _h : fr.length ≤ 4 then s!"(.leaf {reprFrame fr})" else
  let l := fr.take (fr.length / 2)
  let r := fr.drop (fr.length / 2)
  let leftMax := l.foldl (fun k x => max k (Normalize.fingerprint x.1)) 0
  let cut := if r.all (fun x => leftMax < Normalize.fingerprint x.1) then s!"(some {leftMax})" else "none"
  s!"(.fork {cut} {reprIndex l} {reprIndex r})"
termination_by fr.length
decreasing_by all_goals simp; omega

/-- Generate the checked equalities joining bytes to lowered instructions. -/
def chunkedDecode (textName artExpr defPrefix : String) (art : Artifact)
    (chunkSize : Nat := 8) (part : String := "all") (parts : Nat := 1)
    (nativeArgs := false) : IO String := do
  let some text := String.fromUTF8? art.payload | throw (IO.userError "bad utf8")
  let some ts := lex text | throw (IO.userError "bad lex")
  let .word ".version" :: .word ver :: .word ".target" :: ts0 := ts
    | throw (IO.userError "bad header")
  let .ok ts1 := targetsOf ts0 | throw (IO.userError "bad targets")
  let .word ".address_size" :: .word "64" :: tail := ts1
    | throw (IO.userError "bad address size")
  let (md, entry) ← match tail with
    | .word ".extern" :: _ | .word ".shared" :: _ =>
      let .ok (d, rest) := declStmt tail | throw (IO.userError "bad shared declaration")
      let [item] := d.items | throw (IO.userError "expected one shared array")
      let [size] := item.dims | throw (IO.userError "expected a one-dimensional array")
      pure (some ((item.name, size), d), rest)
    | _ => pure (none, tail)
  let .word ".visible" :: .word ".entry" :: .word nm :: .punct '(' :: afterParen := entry
    | throw (IO.userError "bad entry header")
  let (paramToks, restBrace) := afterParen.span (· != .punct '{')
  let .punct '{' :: bodyToks := restBrace | throw (IO.userError "missing {")
  let .ok (ps, dirToks) := paramsOf paramToks | throw (IO.userError "bad params")
  let dirExpr := "[" ++ String.intercalate ", " (dirToks.map reprTok) ++ "]"
  let .ok kdec := decodeKernelText text (some art.symbol) | throw (IO.userError "bad decode")
  let (bodyDecls, simpleChunks) ← splitBodyStructured chunkSize bodyToks
  let mut parsedItems := #[]
  for sc in simpleChunks do
    let some its := parseSimpleBodyChunk sc | throw (IO.userError "parseSimpleBodyChunk failed")
    parsedItems := parsedItems.push its
  let declBItems : List BItem := bodyDecls.map fun (_, _, dc) => BItem.decl dc
  let allRbChunks := declBItems :: parsedItems.toList
  let allBody : List BItem := allRbChunks.flatten
  let totalSteps : Nat := bodyDecls.length + simpleChunks.foldl (fun acc sc => acc + sc.length) 0
  if bodyToks.length <= totalSteps then throw (IO.userError "not enough fuel")
  let extraFuel : Nat := bodyToks.length - totalSteps - 1
  let mods := md.toList.map Prod.snd
  let locals := bodyVars allBody
  let base := (mods.map (·.items.length)).sum
  let .ok (texts, decls) := varsOf (mods ++ ps ++ locals) | throw (IO.userError "varsOf failed")
  let .ok named := namedOf texts decls [nm] allBody | throw (IO.userError "namedOf failed")
  let .ok layout := PTX.buildLayout (decls.drop mods.length ++ decls.take mods.length) named
    | throw (IO.userError "buildLayout failed")
  let names := apart texts
  let .ok V := Vars.of names layout | throw (IO.userError "Vars.of failed")
  let modFrame := frameOf V texts names (List.range base)
  let localNames := names.toList.drop (base + ps.length)
  let frames0 : List Frame := [[], frameOf V texts names (List.range' base ps.length), modFrame]
  -- Simulate readBody chunk-by-chunk
  let used := kdec.sregs
  let mut accs : Array ReadBodyAcc := #[(frames0, [0], 1, used.length, localNames, #[], #[], [], [], [], [])]
  let mut sts : Array DState := #[gridRegs used]
  for cits in allRbChunks do
    let accCur := accs.back!
    let stCur := sts.back!
    match (runChunkDM (readBodySimpleStep used V) cits accCur).run stCur with
    | .ok (some accNext, stNext) =>
      accs := accs.push accNext
      sts := sts.push stNext
    | _ => throw (IO.userError "runChunkDM simulation failed")
  let .ok ((finalBody, finalLits, finalNext, finalNb, finalVns, _finalFr), _finalSt) :=
    (readBody { name := fun _ => none, sreg := gridSlot used } V frames0 used.length localNames allBody 1
      { funcs := [], module := modFrame } 0).run (gridRegs used)
    | throw (IO.userError "readBody simulation failed")
  let .ok (_finalInstrs, finalLabelsOut) := codeOf [finalBody]
    | throw (IO.userError "codeOf simulation failed")
  let nSimple := simpleChunks.length
  let nRb := allRbChunks.length
  let lastFrName := s!"{defPrefix}_fr1"
  let mut out := ""
  let w := kdec.warned
  let warned := if w.unfused + w.uni + w.guardedUni == 0 then "{}" else
    s!"Warned.mk {w.unfused} {w.uni} {w.guardedUni}"
  let vExpr := if !nativeArgs && md.isNone && locals.isEmpty then s!"(abiV1Vars {repr art.symbol})"
    else s!"(Vars.mk [{String.intercalate ", " (V.vars.map reprVar)}])"
  let tsExpr := s!"(.word \".address_size\" :: .word \"64\" :: (modulePrefix {defPrefix}_md ++ .word \".visible\" :: .word \".entry\" :: .word {repr nm} :: .punct '(' :: ({defPrefix}_paramToks ++ .punct '\{' :: {defPrefix}_bodyToks)))"
  let modsExpr := s!"({defPrefix}_md.map Prod.snd).toList"
  if part == "all" || part == "defs" then
    let chars := text.toList
    out := out ++ s!"def {defPrefix}_kernel : KDecoded :=\n  ⟨{reprCode kdec.body},\n   {repr kdec.sregs},\n   {vExpr},\n   {repr kdec.ext}, {repr kdec.dirs}, false, false, {warned}⟩\n\n"
    out := out ++ s!"private def {defPrefix}_md : Option ((String × Option ℕ) × Decl) := {repr md}\n"
    out := out ++ s!"private def {defPrefix}_locals : List Decl :=\n{indentRepr (toString (repr locals))}\n"
    out := out ++ s!"private def {defPrefix}_modFrame : Frame := {reprFrame modFrame}\n"
    out := out ++ s!"private def {defPrefix}_localNames : List String := {repr localNames}\n"
    out := out ++ s!"private def {defPrefix}_text : String := {textName}\n\n"
    if !nativeArgs then
      out := out ++ s!"def {defPrefix}_prog : PtxProgram :=\n  ⟨{repr art.symbol}, {defPrefix}_text, {defPrefix}_kernel, by decide, by decide⟩\n\n"
    out := out ++ s!"private def {defPrefix}_chars : List Char := {repr chars}\n\n"
    out := out ++ s!"private def {defPrefix}_paramToks : List Tok :=\n  [" ++ String.intercalate ", " (paramToks.map reprTok) ++ "]\n\n"
    -- Leading decls
    for ((_w, dtoks, dc), j) in bodyDecls.zipIdx do
      out := out ++ s!"private def {defPrefix}_dt{j} : List Tok :=\n  [" ++ String.intercalate ", " (dtoks.map reprTok) ++ "]\n"
      out := out ++ s!"private def {defPrefix}_dd{j} : Decl :=\n{indentRepr (toString (repr dc))}\n\n"
    let declListExpr := "[" ++ String.intercalate ", " ((List.range bodyDecls.length).map fun j => s!".decl {defPrefix}_dd{j}") ++ "]"
    out := out ++ s!"private def {defPrefix}_bc0 : List BItem := {declListExpr}\n\n"
    -- Simple chunks
    for (sc, i) in simpleChunks.zipIdx do
      let cits := parsedItems[i]!
      out := out ++ s!"private def {defPrefix}_sc{i} : List SimpleBodyTok :=\n  [" ++ String.intercalate ",\n   " (sc.map reprSimpleBodyTok) ++ "]\n\n"
      out := out ++ s!"private def {defPrefix}_bc{i + 1} : List BItem :=\n{indentRepr (toString (repr cits))}\n\n"
    -- Assemble bodyToks & body
    let mut bodyToksExpr := "[.punct '}']"
    let mut bodySimpleExpr := "([] : List BItem)"
    for k in [:nSimple] do
      let i := nSimple - 1 - k
      bodyToksExpr := s!"({defPrefix}_sc{i}.flatMap SimpleBodyTok.toks ++ {bodyToksExpr})"
      bodySimpleExpr := s!"({defPrefix}_bc{i + 1} ++ {bodySimpleExpr})"
    for ((w, _, _), j) in bodyDecls.zipIdx.reverse do
      bodyToksExpr := s!"(.word {repr w} :: {defPrefix}_dt{j} ++ {bodyToksExpr})"
    out := out ++ s!"private def {defPrefix}_bodyToks : List Tok := {bodyToksExpr}\n\n"
    out := out ++ s!"private def {defPrefix}_body : List BItem := {defPrefix}_bc0 ++ {bodySimpleExpr}\n\n"
    out := out ++ s!"private def {defPrefix}_ts0 : List Tok :=\n"
    out := out ++ s!"  [" ++ String.intercalate ", " ((ts0.take (ts0.length - ts1.length)).map reprTok) ++ "] ++ "
    out := out ++ tsExpr ++ "\n\n"
    out := out ++ s!"private def {defPrefix}_ps : List Decl :=\n{indentRepr (toString (repr ps))}\n\n"
    -- Concrete metadata.
    out := out ++ s!"private def {defPrefix}_texts : Array String :=\n{indentRepr (toString (repr texts))}\n"
    out := out ++ s!"private def {defPrefix}_decls : List PTX.VarDecl :=\n{indentRepr (toString (repr decls))}\n"
    out := out ++ s!"private def {defPrefix}_named : List ℕ := {repr named}\n"
    out := out ++ s!"private def {defPrefix}_layout : PTX.MemLayout :=\n{indentRepr (toString (repr layout))}\n"
    out := out ++ s!"private def {defPrefix}_frames : List Frame :=\n{indentRepr (reprFrames frames0)}\n\n"
    -- Certificates store one index and only the changes at each statement boundary.
    let trees := String.intercalate ",\n   " (accs[1]!.1.map reprIndex)
    out := out ++ s!"private def {defPrefix}_index : List Normalize.Index :=\n  [{trees}]\n"
    out := out ++ s!"private def {lastFrName} := {defPrefix}_index.map Normalize.Index.frame\n"
    out := out ++ s!"private theorem {defPrefix}_indexed : Normalize.Indexed {lastFrName} {defPrefix}_index :=\n"
    out := out ++ s!"  Normalize.indexed rfl (by ptx_refl)\n"
    out := out ++ s!"private def {defPrefix}_registers : List (Option ℕ) := {repr (sts.back!.regs)}\n"
    for i in [:nRb + 1] do
      let (_, blks, nb, nx, vns, lits, code, lbls, _, _, _) := accs[i]!
      let st := sts[i]!
      if i < 2 then
        let frName := if i == 0 then s!"{defPrefix}_frames" else lastFrName
        out := out ++ s!"private def {defPrefix}_rb{i} : ReadBodyAcc :=\n"
        out := out ++ s!"  ({frName}, {repr blks}, {nb}, {nx}, {repr vns}, #[], #[], [], [], [], [])\n"
        if i == 1 then
          out := out ++ s!"private theorem {defPrefix}_pc1 : Normalize.count {defPrefix}_rb1 = 0 := rfl\n"
      else
        let prev := accs[i - 1]!
        let deltaCode := (code.toList.drop prev.2.2.2.2.2.2.1.size).toArray
        let deltaLits := (lits.toList.drop prev.2.2.2.2.2.1.size).toArray
        let deltaLabels := lbls.drop prev.2.2.2.2.2.2.2.1.length
        out := out ++ s!"private def {defPrefix}_more{i} : Normalize.Chunk :=\n  ⟨{repr deltaLits},\n{indentRepr (reprCode deltaCode)},\n   {repr deltaLabels}⟩\n"
        out := out ++ s!"private def {defPrefix}_rb{i} := Normalize.extend {defPrefix}_rb{i-1} {defPrefix}_more{i}\n"
        out := out ++ s!"private theorem {defPrefix}_pc{i} : Normalize.count {defPrefix}_rb{i} = {code.size} := by\n"
        out := out ++ s!"  rw [{defPrefix}_rb{i}, Normalize.count_extend, {defPrefix}_pc{i-1}]\n  rfl\n"
      let w := st.warned
      out := out ++ s!"private def {defPrefix}_rs{i} : DState := DState.mk ({defPrefix}_registers.take {st.regs.length}) (Warned.mk {w.unfused} {w.uni} {w.guardedUni}) ({repr st.carry})\n"
    out := out ++ s!"private def {defPrefix}_finalBody : Body :=\n{indentRepr (reprBody finalBody)}\n"
    out := out ++ s!"private def {defPrefix}_finalLabelsOut : List ℕ := {repr finalLabelsOut}\n\n"
  -- No runtime needs the proof checkpoints. The program, raw PTX text and
  -- lowered instructions stay executable. Keep the other data kernel-reducible
  -- without compiling a duplicate C instruction database.
  if part == "all" then
    out := (out.replace "private def " "private noncomputable def ").replace
      s!"private noncomputable def {defPrefix}_text " s!"private def {defPrefix}_text "
  -- Large entry points are split at proof boundaries to keep object files small.
  if part == "defs" then
    return ((out.replace "private def " "noncomputable def ").replace "private theorem " "theorem ").replace
      s!"noncomputable def {defPrefix}_text " s!"def {defPrefix}_text "
  if part != "all" then out := ""
  if part == "body" || part == "all" then
    let words := (simpleChunks.flatten.flatMap spelling).eraseDups
    out := out ++ s!"private def {defPrefix}_heads : Normalize.Dictionary :=\n  [" ++
      String.intercalate ",\n   " (words.map reprDescription) ++ "]\n"
    out := out ++ s!"private theorem {defPrefix}_heads_ok : Normalize.dictionary {repr words} = {defPrefix}_heads := by cbv\n"
    -- 1. Lex proof
    out := out ++ s!"private theorem {defPrefix}_lexed :\n"
    out := out ++ s!"    lex {defPrefix}_text = some (.word \".version\" :: .word {repr ver} :: .word \".target\" :: {defPrefix}_ts0) := by\n"
    out := out ++ s!"  have eq : {defPrefix}_text = String.ofList {defPrefix}_chars := by ptx_refl\n"
    out := out ++ s!"  rw [eq, lex, String.toList_ofList]\n"
    out := out ++ s!"  ptx_refl\n\n"
    -- 2. Targets proof
    out := out ++ s!"private theorem {defPrefix}_targets :\n"
    out := out ++ s!"    targetsOf {defPrefix}_ts0 = .ok {tsExpr} := by\n"
    out := out ++ s!"  unfold {defPrefix}_ts0\n"
    out := out ++ s!"  have h : ∀ r, targetsOf ([" ++ String.intercalate ", " ((ts0.take (ts0.length - ts1.length)).map reprTok) ++ "] ++ .word \".address_size\" :: r) = .ok (.word \".address_size\" :: r) := by intro r; cbv\n"
    out := out ++ s!"  exact h _\n\n"
    -- 3. Params proof
    out := out ++ s!"private theorem {defPrefix}_params :\n"
    out := out ++ s!"    paramsOf ({defPrefix}_paramToks ++ .punct '\{' :: {defPrefix}_bodyToks) = .ok ({defPrefix}_ps, {dirExpr} ++ .punct '\{' :: {defPrefix}_bodyToks) := by\n"
    out := out ++ s!"  have h : ∀ r, paramsOf ({defPrefix}_paramToks ++ r) = .ok ({defPrefix}_ps, {dirExpr} ++ r) := by intro r; cbv\n"
    out := out ++ s!"  exact h _\n\n"
    -- 4. Parse complete declarations and statements.
    for ((w, dt, dc), j) in bodyDecls.zipIdx do
      let step := s!"private theorem {defPrefix}_declStep{j} : ∀ r, declStmt (.word {repr w} :: {defPrefix}_dt{j} ++ r) = .ok ({defPrefix}_dd{j}, r) := by\n"
      out := out ++ step
      if let [.word _, .word familyName, .punct '<', .word k, .punct '>', .punct ';'] := dt then
        if w == ".reg" && Normalize.available familyName then
          let args := s!"{repr dc.ty} {repr familyName} {repr k} {dc.items.length}"
          out := out ++ s!"  have eq : Normalize.regDecl {repr dc.ty} (Normalize.items {repr familyName} {dc.items.length}) = {defPrefix}_dd{j} := by ptx_refl\n"
          out := out ++ s!"  intro r\n  rw [← eq]\n  exact Normalize.rangeDecl {args} r (by cbv) (by cbv) (by cbv) (by cbv) (Normalize.available_ok _ _ (by ptx_refl))\n"
          continue
      out := out ++ "  intro r; cbv\n"
    for i in [:nSimple] do
      out := out ++ s!"private theorem {defPrefix}_boStep{i} : parseSimpleBodyChunk {defPrefix}_sc{i} = some {defPrefix}_bc{i + 1} := by\n  rewrite [Normalize.parseChunk_eq {defPrefix}_heads_ok]\n  ptx_refl\n"
    let mut fuelExpr := s!"({extraFuel} + 1)"
    for k in [:nSimple] do
      let i := nSimple - 1 - k
      fuelExpr := s!"({fuelExpr} + {defPrefix}_sc{i}.length)"
    for _ in [:bodyDecls.length] do
      fuelExpr := s!"({fuelExpr} + 1)"
    out := out ++ s!"private theorem {defPrefix}_bodyParsed : bodyOf {defPrefix}_bodyToks = .ok ({defPrefix}_body, []) := by\n"
    out := out ++ s!"  unfold bodyOf {defPrefix}_body {defPrefix}_bc0\n"
    out := out ++ s!"  have hLen : {defPrefix}_bodyToks.length = {fuelExpr} := by ptx_refl\n"
    out := out ++ s!"  rw [hLen]\n"
    out := out ++ s!"  unfold {defPrefix}_bodyToks\n"
    for ((w, _, _), j) in bodyDecls.zipIdx do
      let side := if w == ".reg" then "Or.inl rfl" else
        if w == ".local" then "Or.inr (Or.inr rfl)" else "Or.inr (Or.inl rfl)"
      out := out ++ s!"  refine bodyOf_go_decl ({side}) {defPrefix}_declStep{j} ?_\n"
    out := out ++ s!"  dsimp only [List.append]\n"
    for i in [:nSimple] do
      out := out ++ s!"  refine bodyOf_go_parseSimple (by rfl) {defPrefix}_boStep{i} ?_\n"
    out := out ++ s!"  exact bodyOf_go_close {extraFuel}\n\n"
    -- 5. topsOf + validParams
    out := out ++ s!"private theorem {defPrefix}_tops :\n"
    out := out ++ s!"    topsOf {tsExpr} =\n"
    out := out ++ s!"      .ok (entryTops ({defPrefix}_md.map Prod.snd) {repr nm} {defPrefix}_ps {defPrefix}_body {repr kdec.dirs}) := by\n"
    out := out ++ s!"  refine topsOf_entry_of_body ?_ {defPrefix}_params (by intro r; cbv) {defPrefix}_bodyParsed\n"
    if md.isSome then
      out := out ++ s!"  intro p h r\n  simp [{defPrefix}_md] at h\n  subst p\n  cbv\n\n"
    else out := out ++ s!"  simp [{defPrefix}_md]\n\n"
    if !nativeArgs then
      out := out ++ s!"private theorem {defPrefix}_sig : validParams {defPrefix}_text {repr art.symbol} = true :=\n"
      out := out ++ s!"  validParams_of_tops {defPrefix}_lexed (by rw [{defPrefix}_targets]; exact {defPrefix}_tops) (by ptx_refl)\n\n"
    -- 6. Concrete metadata lemmas
    out := out ++ s!"private theorem {defPrefix}_hVars : varsOf ({modsExpr} ++ {defPrefix}_ps ++ {defPrefix}_locals) = .ok ({defPrefix}_texts, {defPrefix}_decls) := by cbv\n"
    out := out ++ s!"private theorem {defPrefix}_hNamed : namedOf {defPrefix}_texts {defPrefix}_decls [{repr nm}] {defPrefix}_body = .ok {defPrefix}_named := by ptx_refl\n"
    out := out ++ s!"private theorem {defPrefix}_hLayout : PTX.buildLayout ({defPrefix}_decls.drop {modsExpr}.length ++ {defPrefix}_decls.take {modsExpr}.length) {defPrefix}_named = .ok {defPrefix}_layout := by cbv\n"
    out := out ++ s!"private theorem {defPrefix}_hV : Vars.of (apart {defPrefix}_texts) {defPrefix}_layout = .ok {vExpr} := by cbv\n"
    out := out ++ s!"private theorem {defPrefix}_hModule : frameOf {vExpr} {defPrefix}_texts (apart {defPrefix}_texts) (List.range {base}) = {defPrefix}_modFrame := by cbv\n"
    out := out ++ s!"private theorem {defPrefix}_hFrames : [[], frameOf {vExpr} {defPrefix}_texts (apart {defPrefix}_texts) (List.range' {base} {defPrefix}_ps.length), {defPrefix}_modFrame] = {defPrefix}_frames := by cbv\n\n"
  if part == "body" then return (out.replace "private theorem " "theorem ").replace "private def " "def "
  if part != "all" then out := ""
  -- 7. A late readBody step contains more live registers than an early one.
  let weight (i : ℕ) := i * (i + nRb)
  if part != "final" then
    for i in [:nRb] do
      if part != "all" && part != toString (weight i * parts / weight nRb) then continue
      out := out ++ s!"private theorem {defPrefix}_rbStep{i} : (runChunkDM (readBodySimpleStep {repr used} {vExpr}) {defPrefix}_bc{i} {defPrefix}_rb{i}).run {defPrefix}_rs{i} = .ok (some {defPrefix}_rb{i + 1}, {defPrefix}_rs{i + 1}) := by\n"
      if i == 0 then
        out := out ++ s!"  rewrite [Normalize.step_eq]\n  ptx_refl\n\n"
      else
        out := out ++ s!"  exact Normalize.checkChunk (pre := {defPrefix}_rb{i}) (c := {defPrefix}_more{i+1}) {defPrefix}_indexed rfl {defPrefix}_pc{i} _ (by ptx_refl)\n\n"
    -- Publish the verified prefix after each shard. Successive shards depend
    -- only on the previous checkpoint, so the exhausting register proofs for
    -- a single large kernel do not all run at once during a clean build.
    if let some shard := part.toNat? then
      let inside := fun i => weight i * parts / weight nRb == shard
      let indices := (List.range nRb).filter inside
      let some lo := indices.head? | throw (IO.userError "empty decode shard")
      let hi := lo + indices.length
      let past := fun j : ℕ => s!"{defPrefix}_rb{j}"
      let consume := fun i j => (List.range' i (j-i)).foldr
        (fun k xs => s!"({defPrefix}_bc{k} ++ {xs})") "tail"
      let step := s!"(readBodySimpleStep {repr used} {vExpr})"
      out := out ++ s!"theorem {defPrefix}_readThrough{shard} (tail : List BItem)\n"
      out := out ++ s!"    (h : (forIn tail {past hi} {step}).run {defPrefix}_rs{hi} = .ok ({past nRb}, {defPrefix}_rs{nRb})) :\n"
      out := out ++ s!"    (forIn {consume 0 hi} {defPrefix}_rb0 {step}).run {defPrefix}_rs0 = .ok ({past nRb}, {defPrefix}_rs{nRb}) := by\n"
      if shard > 0 then
        out := out ++ s!"  apply {defPrefix}_readThrough{shard-1} {consume lo hi}\n"
      for i in indices do
        out := out ++ s!"  refine list_forIn_append_dm _ {defPrefix}_bc{i} _ {defPrefix}_rb{i} {defPrefix}_rb{i+1} {past nRb} {defPrefix}_rs{i} {defPrefix}_rs{i+1} {defPrefix}_rs{nRb} {defPrefix}_rbStep{i} ?_\n"
      out := out ++ "  exact h\n"
    if part != "all" then return out.replace "private theorem " "theorem "
  out := out ++ s!"private theorem {defPrefix}_hFin : readBodyFinalize {defPrefix}_rb{nRb} = ({defPrefix}_finalBody, {repr finalLits}, {finalNext}, {finalNb}, {repr finalVns}, {lastFrName}.headD []) := by\n"
  let suffixes := (List.range (nRb-1)).map (fun i => s!"{defPrefix}_more{i+2}")
  out := out ++ s!"  rw [Normalize.join_eq (last := {defPrefix}_rb{nRb}) {defPrefix}_rb1 [{String.intercalate ", " suffixes}] rfl]\n"
  out := out ++ "  unfold readBodyFinalize\n  rewrite [Normalize.map_eq]\n  ptx_refl\n"
  out := out ++ s!"\nprivate theorem {defPrefix}_hRead :\n"
  out := out ++ s!"    (readBody \{ name := fun _ => none, sreg := gridSlot {repr used} } {vExpr} {defPrefix}_frames (gridRegs {repr used}).regs.length {defPrefix}_localNames {defPrefix}_body 1 \{ funcs := [], module := {defPrefix}_modFrame } 0).run (gridRegs {repr used}) =\n"
  out := out ++ s!"      .ok (({defPrefix}_finalBody, {repr finalLits}, {finalNext}, {finalNb}, {repr finalVns}, {lastFrName}.headD []), {defPrefix}_rs{nRb}) := by\n"
  out := out ++ s!"  rw [← {defPrefix}_hFin]\n"
  out := out ++ s!"  apply readBody_eq_forIn {repr used}\n"
  out := out ++ s!"  unfold {defPrefix}_body\n"
  if part == "final" then
    out := out ++ s!"  exact {defPrefix}_readThrough{parts-1} [] (list_forIn_nil_dm _ _ _)\n"
  else
    for i in [:nRb] do
      out := out ++ s!"  refine list_forIn_append_dm _ {defPrefix}_bc{i} _ {defPrefix}_rb{i} {defPrefix}_rb{i + 1} {defPrefix}_rb{nRb} {defPrefix}_rs{i} {defPrefix}_rs{i + 1} {defPrefix}_rs{nRb} {defPrefix}_rbStep{i} ?_\n"
    out := out ++ s!"  exact list_forIn_nil_dm _ _ _\n\n"
  out := out ++ s!"private theorem {defPrefix}_hCode : codeOf [{defPrefix}_finalBody] = .ok ({defPrefix}_kernel.body, {defPrefix}_finalLabelsOut) := by\n  unfold codeOf\n  rewrite [Normalize.linear_eq]\n  ptx_refl\n\n"
  out := out ++ s!"private theorem {defPrefix}_parsed : decodeKernelText {defPrefix}_text (some {repr art.symbol}) = .ok {defPrefix}_kernel :=\n"
  out := out ++ s!"  decodeKernelText_of_steps (used := {repr used}) (locals := {defPrefix}_locals) (base := {base}) (ext := {repr kdec.ext})\n"
  out := out ++ s!"    (by decide) {defPrefix}_lexed {defPrefix}_targets {defPrefix}_tops\n"
  out := out ++ s!"    (by ptx_refl) (by rfl) (by rfl) (by ptx_refl) (by ptx_refl) (by rfl) (by rfl)\n"
  out := out ++ s!"    (by rfl) (by ptx_refl) (by ptx_refl)\n"
  out := out ++ s!"    {defPrefix}_hVars {defPrefix}_hNamed (by cbv)\n"
  out := out ++ s!"    {defPrefix}_hLayout {defPrefix}_hV (by ptx_refl)\n"
  out := out ++ s!"    {defPrefix}_hModule {defPrefix}_hFrames (by cbv) {defPrefix}_hRead {defPrefix}_hCode\n\n"
  -- The older raw matrix kernels pass structs by value. Their argument sizes
  -- and placement are checked by KLaunch.Admits in the execution theorem.
  if nativeArgs then
    out := out ++ s!"theorem {defPrefix}_ptx_decoded : decodeEntry {artExpr} = some {defPrefix}_kernel :=\n"
    out := out ++ s!"  decodeEntry_of_parse {defPrefix}_parsed\n"
    return out
  -- 8. Top-level decodePtx theorem
  out := out ++ s!"theorem {defPrefix}_ptx_decoded : decodePtx {artExpr} = some {defPrefix}_prog := by\n"
  out := out ++ s!"  have hart : {artExpr} = ⟨{defPrefix}_prog.symbol, {defPrefix}_prog.text.toUTF8⟩ := by rfl\n"
  out := out ++ s!"  rw [hart]\n"
  out := out ++ s!"  exact decodePtx_of_parse {defPrefix}_prog {defPrefix}_sig {defPrefix}_parsed\n\n"
  return out

end PtxSym

namespace PtxSym.Generate

open Lean Elab Command

/-- Elaborate the proof independently of the generator. Even the reified character list
has to agree with the input string by kernel reduction. -/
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

/-- Generate ordinary Lean proofs of lexing, parsing, register assignment, lowering and
ABI checks. The theorem mentions the independently imported artifact, so a discrepancy
in the generator or the entry name must fail during elaboration. -/
elab "certify_ptx " base:ident " from " text:ident " entry " symbol:str " stage " stageName:str count:num rawArgs:("native_args")? : command => do
  let srcName ← resolveGlobalConstNoOverload text
  let info ← getConstInfo srcName
  let some (.lit (.strVal src)) := info.value?
    | throwErrorAt text "expected a PTX string loaded with include_str"
  let stem := base.getId.toString
  let source ← chunkedDecode text.getId.toString (stem ++ "Art") stem
    ⟨symbol.getString, src.toUTF8⟩ (chunkSize := if src.utf8ByteSize > 24000 then 16 else 8)
    (part := stageName.getString)
    (parts := count.getNat) (nativeArgs := rawArgs.isSome)
  -- These generated offsets describe the transient certificate, not the file.
  withEnableInfoTree false do
    elaborate source

end PtxSym.Generate
