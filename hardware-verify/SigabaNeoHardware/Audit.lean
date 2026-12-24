import Lean
import SigabaNeoHardware.Equiv
import SigabaNeoHardware.X86
import SigabaNeoHardware.PTX

/-!
# Isolated Opcode Equivalence Audit (`#sigaba_verify_opcodes`)

Independent checker loaded inside a Bubblewrap sandbox with `loadExts := false` (zero candidate
initializers run). Mirrors `SigabaNeo/Trusted/Check.lean` locally without modifying Core:

- Enforces module ownership and forbids user-written `unsafe`, `partial`, `@[implemented_by]`,
  and `@[extern]` across all local modules.
- Replays all local, IR, submission, and certificate modules in a fresh kernel environment.
- Reconstructs expected `DetEquiv` / `RandEquiv` propositions against trusted ISA semantics
  (`x86Semantics` / `ptxSemantics`), rejecting candidate-supplied `RelationalSemantics`.
- Enforces all four scopes: `opcodes_symbolic`, `opcodes_profile`, `submission_bound`, and
  `approved_submission_bound` (including two-tier `(S_sem, S_hw)` & compiler `C` `isDefEq`
  binding, injective `opId`, full table coverage, concrete `fits` + `Nonempty` witnesses,
  and approved problem closure matching).
- Checks standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) across every proof,
  profile witness, and binding root.
- Evaluates every replayed `BackendArtifact.payload` literal directly in `MetaM`, computes its
  SHA-256 in pure Lean, and emits the evaluated ABI/launch metadata into `/out/result.json`.
-/

open Lean Elab Command Meta

namespace SigabaNeo.Hardware.Audit

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def moduleOf? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?

def runCore (env : Environment) (x : CoreM α) : IO α := do
  let ctx : Core.Context := { fileName := "<sigaba-hardware-audit>", fileMap := default, maxHeartbeats := 0 }
  return (← x.toIO ctx { env }).1

def runMeta (env : Environment) (x : MetaM α) : IO α :=
  runCore env ((withTransparency .all x).run' {} {})

/-! ### Pure Lean FIPS 180-4 SHA-256 over `ByteArray` -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def hexDigit (n : UInt8) : Char :=
  let v := n.toNat
  if v < 10 then Char.ofNat (48 + v) else Char.ofNat (87 + v)

private def u32ToHex (w : UInt32) : String :=
  Id.run do
    let mut s := ""
    for i in [0:8] do
      let shift := UInt32.ofNat ((7 - i) * 4)
      let nib := ((w >>> shift) &&& 0xF).toUInt8
      s := s.push (hexDigit nib)
    return s

def sha256Hex (msg : ByteArray) : String := Id.run do
  let bitLen : UInt64 := UInt64.ofNat msg.size * 8
  let rem := (msg.size + 1) % 64
  let padZeros := if rem ≤ 56 then 56 - rem else 120 - rem
  let mut padded := Array.mkEmpty (msg.size + 1 + padZeros + 8)
  for b in msg.data do
    padded := padded.push b
  padded := padded.push 0x80
  for _ in [0:padZeros] do
    padded := padded.push 0x00
  for i in [0:8] do
    let shift := UInt64.ofNat ((7 - i) * 8)
    padded := padded.push (((bitLen >>> shift) &&& 0xFF).toUInt8)
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let blocks := padded.size / 64
  for blk in [0:blocks] do
    let base := blk * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [0:16] do
      let off := base + i * 4
      let b0 := padded[off]!.toUInt32
      let b1 := padded[off + 1]!.toUInt32
      let b2 := padded[off + 2]!.toUInt32
      let b3 := padded[off + 3]!.toUInt32
      w := w.set! i ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
      let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut hh := h7
    for i in [0:64] do
      let S1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := hh + S1 + ch + sha256K[i]! + w[i]!
      let S0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := S0 + maj
      hh := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + temp2
    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + hh
  return u32ToHex h0 ++ u32ToHex h1 ++ u32ToHex h2 ++ u32ToHex h3 ++
         u32ToHex h4 ++ u32ToHex h5 ++ u32ToHex h6 ++ u32ToHex h7

/-! ### Local Mirror of Core `Check.lean` Policy Checks -/

private def problemIndex (env : Environment) (owner p : Name) : Except String Expr := do
  for n in [p, p ++ `assumptions, p ++ `registry] do
    unless moduleOf? env n == some owner do
      throw s!"problem declaration {n} is not owned by {owner}"
    let some (.defnInfo d) := env.find? n | throw s!"expected problem definition {n}"
    unless d.levelParams.isEmpty && d.safety == .safe do
      throw s!"expected a closed problem definition {n}"
  let some (.defnInfo prim) := env.find? p | throw s!"missing problem {p}"
  let some (.defnInfo families) := env.find? (p ++ `assumptions)
    | throw s!"missing assumptions of {p}"
  let some (.defnInfo registry) := env.find? (p ++ `registry)
    | throw s!"missing registry of {p}"
  let .forallE _ index family _ := families.type.consumeMData
    | throw s!"invalid assumption family of {p}"
  unless prim.type.getForallBody.isConstOf `SigabaNeo.Primitive &&
      family.isConstOf `SigabaNeo.Assumption &&
      registry.value.consumeMData ==
        mkApp2 (mkConst `SigabaNeo.Registry.of) index (mkConst (p ++ `assumptions)) do
    throw s!"invalid primitive or registry of {p}"
  return index

private def bindSubmission (env : Environment) (owner u : Name) : Except String (Name × Name × Expr) := do
  let some (.thmInfo proof) := env.find? u | throw s!"there is no theorem {u}"
  for n in [u, u ++ `data, u ++ `target] do
    unless moduleOf? env n == some owner do throw s!"{n} is not declared by {owner}"
  let bad := s!"expected a closed submission {u} for {u}.data"
  let some (.defnInfo target) := env.find? (u ++ `target) | throw bad
  let some (.defnInfo data) := env.find? (u ++ `data) | throw bad
  let ty := data.type.consumeMData
  unless proof.levelParams.isEmpty && proof.type == mkConst (u ++ `target) &&
      target.levelParams.isEmpty && data.levelParams.isEmpty &&
      target.safety == .safe && data.safety == .safe &&
      ty.isAppOfArity `SigabaNeo.Submission 2 &&
      data.value.consumeMData.isAppOfArity `SigabaNeo.Submission.mk 6 do
    throw bad
  let primitive := ty.appFn!.appArg!.consumeMData
  let some p := primitive.getAppFn.constName? | throw bad
  let some problemOwner := moduleOf? env p | throw bad
  let index ← problemIndex env problemOwner p
  let goal := mkApp4 (mkConst `SigabaNeo.Submission.Goal) index primitive
    (mkConst (p ++ `assumptions)) (mkConst (u ++ `data))
  unless ty.appArg!.consumeMData == mkConst (p ++ `registry) &&
      target.value.consumeMData == goal do throw bad
  -- Extract `impl` field (index 3 of 6 arguments to `SigabaNeo.Submission.mk`)
  let args := data.value.consumeMData.getAppArgs
  let some implExpr := args[3]? | throw bad
  return (p, problemOwner, implExpr)

private def compilerAux (env : Environment) (mod : Name) : Name → Bool
  | n@(.str f "_unsafe_rec") => match env.find? n, env.find? f with
    | some (.defnInfo d), some (.defnInfo g) =>
      d.safety == .partial && g.safety == .safe && moduleOf? env f == some mod &&
      d.levelParams == g.levelParams && d.type == g.type &&
      !isExtern env n && (Compiler.getImplementedBy? env n).isNone
    | _, _ => false
  | n@(.str (.str t "ctorIdx") "_impl") => match env.find? n, env.find? (.str t "ctorIdx") with
    | some (.defnInfo d), some (.defnInfo c) =>
      d.safety == .unsafe && c.safety == .safe && dataType t &&
      moduleOf? env (.str t "ctorIdx") == some mod &&
      Compiler.getImplementedBy? env (.str t "ctorIdx") == some n &&
      d.levelParams == c.levelParams && d.type == c.type &&
      !isExtern env n && (Compiler.getImplementedBy? env n).isNone
    | _, _ => false
  | n@(.str t "ctorIdx") => match env.find? n with
    | some (.defnInfo d) => d.safety == .safe && dataType t &&
      Compiler.getImplementedBy? env n == some (n ++ `_impl) &&
      !isExtern env n
    | _ => false
  | _ => false
where
  dataType (t : Name) : Bool := match env.find? t with
    | some (.inductInfo i) => moduleOf? env t == some mod && resultSort i.type
    | _ => false
  resultSort : Expr → Bool
    | .forallE _ _ b _ => resultSort b
    | .sort l => l.isNeverZero
    | _ => false

private def forbiddenCode (env : Environment) (modules : NameSet) : Array String := Id.run do
  let mut issues := #[]
  for mod in modules do
    let some i := env.getModuleIdx? mod | continue
    for ci in env.header.moduleData[i.toNat]!.constants do
      if compilerAux env mod ci.name then continue
      let why := if ci.isUnsafe then "unsafe" else if ci.isPartial then "partial"
        else if (Compiler.getImplementedBy? env ci.name).isSome then "implemented_by"
        else if isExtern env ci.name then "extern" else ""
      if !why.isEmpty then issues := issues.push s!"{ci.name} is {why}"
  return issues

private def localClosure (env : Environment) (root : Name) (sources : NameSet) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [root]
  while let m :: tail := todo do
    todo := tail
    if seen.contains m || !sources.contains m then continue
    seen := seen.insert m
    if let some i := env.getModuleIdx? m then
      todo := env.header.moduleData[i.toNat]!.imports.toList.map (·.module) ++ todo
  return seen

def replayModules (env : Environment) (modules : Array Name) : IO Environment := do
  let replay : NameSet := .ofList modules.toList
  let imports := env.header.moduleNames.filter (!replay.contains ·)
  let base ← importModules (imports.map ({ module := · })) {} (loadExts := false)
  for m in base.header.moduleNames do
    if replay.contains m then throw <| IO.userError s!"replay base already contains {m}"
  let mut new : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in env.constants.map₁.toList do
    if (moduleOf? env n).any replay.contains then new := new.insert n ci
  return .ofKernelEnv (← base.toKernelEnv.replay new)

def proofAxioms (env : Environment) (n : Name) : IO (Array Name) :=
  runCore env (collectAxioms n)

/-! ### Kernel-Faithful `MetaM` Closed Literal Evaluators (Zero Native Candidate Code Execution) -/

-- Replay environments carry no elaborator extensions or realization context.
-- Closed terms can be checked, reduced and compared by the kernel directly.
private def kernelWhnf (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok v => return v
  | .error _ => throwError "kernel reduction failed"

private def kernelType (e : Expr) : MetaM Expr := do
  match Kernel.check (← getEnv) (← getLCtx) e with
  | .ok ty => return ty
  | .error _ => throwError "kernel type check failed"

private def kernelEq (a b : Expr) : MetaM Bool := do
  return Kernel.isDefEqGuarded (← getEnv) (← getLCtx) a b

private partial def evalNatExpr (e : Expr) : MetaM Nat := do
  let e ← kernelWhnf e
  match e with
  | .lit (.natVal n) => return n
  | _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``Nat.zero && args.isEmpty then return 0
    if fn.isConstOf ``Nat.succ && args.size == 1 then return (← evalNatExpr args[0]!) + 1
    throwError "cannot reduce Nat expression: {e}"

private partial def evalBoolExpr (e : Expr) : MetaM Bool := do
  let e ← kernelWhnf e
  if e.isConstOf ``Bool.true then return true
  if e.isConstOf ``Bool.false then return false
  throwError "cannot reduce Bool expression: {e}"

private partial def evalUInt8Expr (e : Expr) : MetaM UInt8 := do
  let n ← evalNatExpr (mkApp (mkConst ``UInt8.toNat) e)
  return UInt8.ofNat n

private partial def evalUInt32Expr (e : Expr) : MetaM UInt32 := do
  let n ← evalNatExpr (mkApp (mkConst ``UInt32.toNat) e)
  return UInt32.ofNat n

private partial def evalUInt64Expr (e : Expr) : MetaM UInt64 := do
  let n ← evalNatExpr (mkApp (mkConst ``UInt64.toNat) e)
  return UInt64.ofNat n

private partial def evalCharExpr (e : Expr) : MetaM Char := do
  let n ← evalNatExpr (mkApp (mkConst ``Char.toNat) e)
  return Char.ofNat n

private partial def evalListExpr (f : Expr → MetaM α) (e : Expr) : MetaM (List α) := do
  let e ← kernelWhnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``List.nil then return []
  if fn.isConstOf ``List.cons && args.size == 3 then
    let h ← f args[1]!
    let t ← evalListExpr f args[2]!
    return h :: t
  throwError "cannot reduce List expression: {e}"

private partial def evalArrayExpr (f : Expr → MetaM α) (e : Expr) : MetaM (Array α) := do
  let e ← kernelWhnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``Array.mk && args.size == 2 then
    return (← evalListExpr f args[1]!).toArray
  throwError "cannot reduce Array expression: {e}"

private partial def evalStringExpr (e : Expr) : MetaM String := do
  let e ← kernelWhnf e
  match e with
  | .lit (.strVal s) => return s
  | _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``String.ofList && args.size == 1 then
      let cs ← evalListExpr evalCharExpr args[0]!
      return String.ofList cs
    let cs ← evalListExpr evalCharExpr (mkApp (mkConst ``String.toList) e)
    return String.ofList cs

private partial def evalOptionExpr (f : Expr → MetaM α) (e : Expr) : MetaM (Option α) := do
  let e ← kernelWhnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``Option.none then return none
  if fn.isConstOf ``Option.some && args.size == 2 then return some (← f args[1]!)
  throwError "cannot reduce Option expression: {e}"

private partial def evalPairExpr (f : Expr → MetaM α) (g : Expr → MetaM β) (e : Expr) : MetaM (α × β) := do
  let e ← kernelWhnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``Prod.mk && args.size == 4 then
    return (← f args[2]!, ← g args[3]!)
  throwError "cannot reduce Prod expression: {e}"

private partial def evalNameExpr (e : Expr) : MetaM Name := do
  let e ← kernelWhnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``Lean.Name.anonymous then return .anonymous
  if fn.isConstOf ``Lean.Name.str && args.size == 2 then
    return .str (← evalNameExpr args[0]!) (← evalStringExpr args[1]!)
  if fn.isConstOf ``Lean.Name.num && args.size == 2 then
    return .num (← evalNameExpr args[0]!) (← evalNatExpr args[1]!)
  throwError "cannot reduce Name expression: {e}"

private partial def evalByteArrayExpr (e : Expr) : MetaM ByteArray := do
  -- Reduce the trusted image constructor from its three replayed arguments.
  -- Expanding the page padding into a recursive List risks overflowing the checker.
  if let some image ← whnfUntil e ``SigabaNeo.Hardware.X86.buildImage then
    let args := image.getAppArgs
    if args.size == 3 then
      return SigabaNeo.Hardware.X86.buildImage (← evalByteArrayExpr args[0]!) (← evalByteArrayExpr args[1]!)
        (← evalUInt32Expr args[2]!)
  let e ← kernelWhnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``ByteArray.mk && args.size == 1 then
    let arr ← evalArrayExpr evalUInt8Expr args[0]!
    return ByteArray.mk arr
  let sz ← evalNatExpr (mkApp (mkConst ``ByteArray.size) e)
  let mut out := Array.mkEmpty sz
  for i in [0:sz] do
    let b ← evalUInt8Expr (mkApp2 (mkConst ``ByteArray.get!) e (mkNatLit i))
    out := out.push b
  return ByteArray.mk out

private def evalBackendKindExpr (e : Expr) : MetaM BackendKind := do
  let e ← kernelWhnf e
  if e.isConstOf ``BackendKind.x86_64 then return .x86_64
  if e.isConstOf ``BackendKind.ptx then return .ptx
  throwError "cannot reduce BackendKind expression: {e}"

private def evalOpcodeCertKindExpr (e : Expr) : MetaM OpcodeCertKind := do
  let e ← kernelWhnf e
  if e.isConstOf ``OpcodeCertKind.det then return .det
  if e.isConstOf ``OpcodeCertKind.rand then return .rand
  throwError "cannot reduce OpcodeCertKind expression: {e}"

private def evalBackendArtifactExpr (e : Expr) : MetaM BackendArtifact := do
  let e ← kernelWhnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``BackendArtifact.mk && args.size == 3 then
    return {
      kind := ← evalBackendKindExpr args[0]!
      symbol := ← evalStringExpr args[1]!
      payload := ← evalByteArrayExpr args[2]!
    }
  throwError "cannot reduce BackendArtifact expression: {e}"

private def evalPtxLaunchConfigExpr (e : Expr) : MetaM PtxLaunchConfig := do
  let e ← kernelWhnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``PtxLaunchConfig.mk && args.size == 8 then
    return {
      gridX := ← evalUInt32Expr args[0]!
      gridY := ← evalUInt32Expr args[1]!
      gridZ := ← evalUInt32Expr args[2]!
      blockX := ← evalUInt32Expr args[3]!
      blockY := ← evalUInt32Expr args[4]!
      blockZ := ← evalUInt32Expr args[5]!
      sharedBytes := ← evalUInt32Expr args[6]!
      cooperative := ← evalBoolExpr args[7]!
    }
  throwError "cannot reduce PtxLaunchConfig expression: {e}"

private def evalAffineFormulaExpr (e : Expr) : MetaM AffineFormula := do
  let e ← kernelWhnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``AffineFormula.mk && args.size == 3 then
    return {
      base := ← evalUInt64Expr args[0]!
      startCoeff := ← evalUInt64Expr args[1]!
      lenCoeff := ← evalUInt64Expr args[2]!
    }
  throwError "cannot reduce AffineFormula expression: {e}"

private def evalPtxLaunchAffineExpr (e : Expr) : MetaM PtxLaunchAffine := do
  let e ← kernelWhnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``PtxLaunchAffine.mk && args.size == 8 then
    return {
      gridX := ← evalAffineFormulaExpr args[0]!
      gridY := ← evalAffineFormulaExpr args[1]!
      gridZ := ← evalAffineFormulaExpr args[2]!
      blockX := ← evalAffineFormulaExpr args[3]!
      blockY := ← evalAffineFormulaExpr args[4]!
      blockZ := ← evalAffineFormulaExpr args[5]!
      sharedBytes := ← evalAffineFormulaExpr args[6]!
      cooperative := ← evalBoolExpr args[7]!
    }
  throwError "cannot reduce PtxLaunchAffine expression: {e}"

private def evalExactProfileSpecExpr (e : Expr) : MetaM ExactProfileSpec := do
  let e ← kernelWhnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``ExactProfileSpec.mk && args.size == 11 then
    return {
      numInputs := ← evalNatExpr args[0]!
      numOutputs := ← evalNatExpr args[1]!
      allowedAliases := ← evalListExpr (evalPairExpr evalNatExpr evalNatExpr) args[2]!
      scalarParams := ← evalListExpr evalUInt64Expr args[3]!
      inSizes := ← evalListExpr evalNatExpr args[4]!
      outSizes := ← evalListExpr evalNatExpr args[5]!
      inAligns := ← evalListExpr evalNatExpr args[6]!
      outAligns := ← evalListExpr evalNatExpr args[7]!
      scratchBytes := ← evalNatExpr args[8]!
      coinBytes := ← evalNatExpr args[9]!
      ptxLaunch := ← evalOptionExpr evalPtxLaunchConfigExpr args[10]!
    }
  throwError "cannot reduce ExactProfileSpec expression: {e}"

private def evalTileRangeProfileSpecExpr (e : Expr) : MetaM TileRangeProfileSpec := do
  let e ← kernelWhnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``TileRangeProfileSpec.mk && args.size == 15 then
    return {
      minStart := ← evalNatExpr args[0]!
      maxStart := ← evalNatExpr args[1]!
      minLen := ← evalNatExpr args[2]!
      maxLen := ← evalNatExpr args[3]!
      numInputs := ← evalNatExpr args[4]!
      numOutputs := ← evalNatExpr args[5]!
      allowedAliases := ← evalListExpr (evalPairExpr evalNatExpr evalNatExpr) args[6]!
      scalarParams := ← evalListExpr evalAffineFormulaExpr args[7]!
      inSizes := ← evalListExpr evalAffineFormulaExpr args[8]!
      outSizes := ← evalListExpr evalAffineFormulaExpr args[9]!
      inAligns := ← evalListExpr evalNatExpr args[10]!
      outAligns := ← evalListExpr evalNatExpr args[11]!
      scratchBytes := ← evalAffineFormulaExpr args[12]!
      coinBytes := ← evalAffineFormulaExpr args[13]!
      ptxLaunch := ← evalOptionExpr evalPtxLaunchAffineExpr args[14]!
    }
  throwError "cannot reduce TileRangeProfileSpec expression: {e}"

private def evalAuditEntryRefExpr (e : Expr) : MetaM AuditEntryRef := do
  let e ← kernelWhnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``AuditEntryRef.mk && args.size == 7 then
    return {
      opId := ← evalStringExpr args[0]!
      backend := ← evalBackendKindExpr args[1]!
      kind := ← evalOpcodeCertKindExpr args[2]!
      equivTheorem := ← evalNameExpr args[3]!
      profiles := ← evalListExpr evalNameExpr args[4]!
      specKeyName := ← evalOptionExpr evalNameExpr args[5]!
      specKeyIndex := ← evalOptionExpr evalNatExpr args[6]!
    }
  throwError "cannot reduce AuditEntryRef expression: {e}"

private def evalOpcodeAuditCertExpr (e : Expr) : MetaM OpcodeAuditCert := do
  let e ← kernelWhnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``OpcodeAuditCert.mk && args.size == 1 then
    return { entries := ← evalListExpr evalAuditEntryRefExpr args[0]! }
  throwError "cannot reduce OpcodeAuditCert expression: {e}"

/-! ### JSON Serialization for Evaluated Profiles -/

private def backendKindStr : BackendKind → String
  | .x86_64 => "x86_64"
  | .ptx => "ptx"

private def ptxLaunchToJson (cfg : PtxLaunchConfig) : Json :=
  Json.mkObj [
    ("grid", toJson #[cfg.gridX.toNat, cfg.gridY.toNat, cfg.gridZ.toNat]),
    ("block", toJson #[cfg.blockX.toNat, cfg.blockY.toNat, cfg.blockZ.toNat]),
    ("sharedBytes", toJson cfg.sharedBytes.toNat),
    ("cooperative", toJson cfg.cooperative)
  ]

private def affineToJson (f : AffineFormula) : Json :=
  Json.mkObj [
    ("base", toJson f.base.toNat),
    ("startCoeff", toJson f.startCoeff.toNat),
    ("lenCoeff", toJson f.lenCoeff.toNat)
  ]

private def ptxLaunchAffineToJson (cfg : PtxLaunchAffine) : Json :=
  Json.mkObj [
    ("grid", Json.arr #[affineToJson cfg.gridX, affineToJson cfg.gridY, affineToJson cfg.gridZ]),
    ("block", Json.arr #[affineToJson cfg.blockX, affineToJson cfg.blockY, affineToJson cfg.blockZ]),
    ("sharedBytes", affineToJson cfg.sharedBytes),
    ("cooperative", toJson cfg.cooperative)
  ]

private def exactProfileToJson (spec : ExactProfileSpec) : Json :=
  let base := [
    ("kind", Json.str "exact"),
    ("numInputs", toJson spec.numInputs),
    ("numOutputs", toJson spec.numOutputs),
    ("allowedAliases", Json.arr (spec.allowedAliases.toArray.map fun (i, j) => toJson #[i, j])),
    ("scalarParams", toJson (spec.scalarParams.map UInt64.toNat)),
    ("inSizes", toJson spec.inSizes),
    ("outSizes", toJson spec.outSizes),
    ("inAligns", toJson spec.inAligns),
    ("outAligns", toJson spec.outAligns),
    ("scratchBytes", toJson spec.scratchBytes),
    ("coinBytes", toJson spec.coinBytes)
  ]
  let withPtx := match spec.ptxLaunch with
    | some cfg => base ++ [("ptxLaunch", ptxLaunchToJson cfg)]
    | none => base
  Json.mkObj withPtx

private def tileRangeProfileToJson (spec : TileRangeProfileSpec) : Json :=
  let base := [
    ("kind", Json.str "tile_range"),
    ("tileStartRange", toJson #[spec.minStart, spec.maxStart]),
    ("tileLenRange", toJson #[spec.minLen, spec.maxLen]),
    ("numInputs", toJson spec.numInputs),
    ("numOutputs", toJson spec.numOutputs),
    ("allowedAliases", Json.arr (spec.allowedAliases.toArray.map fun (i, j) => toJson #[i, j])),
    ("scalarParams", Json.arr (spec.scalarParams.toArray.map affineToJson)),
    ("inSizes", Json.arr (spec.inSizes.toArray.map affineToJson)),
    ("outSizes", Json.arr (spec.outSizes.toArray.map affineToJson)),
    ("inAligns", toJson spec.inAligns),
    ("outAligns", toJson spec.outAligns),
    ("scratchBytes", affineToJson spec.scratchBytes),
    ("coinBytes", affineToJson spec.coinBytes)
  ]
  let withPtx := match spec.ptxLaunch with
    | some cfg => base ++ [("ptxLaunch", ptxLaunchAffineToJson cfg)]
    | none => base
  Json.mkObj withPtx

/-! ### Two-Tier IR Spec Inspection (Zero `SigabaNeoHardware` Imports Required in `S_sem`) -/

private structure SemSpecView where
  opType     : Expr
  keys       : List (String × Expr) -- (canonical key label, key Expr)
  isFinMode  : Bool
  paramFn    : Expr
  tmFamily   : Expr
  inFn       : Expr
  outFn      : Expr
  fitsFn     : Expr
  encInFn    : Expr
  encOutOpt  : Expr
  opIdFn     : Expr
  opIds      : List (String × String) -- (canonical key label, evaluated opId)

private def projectStructField (base : Expr) (fieldName : Name) : MetaM Expr := do
  let ty ← kernelWhnf (← kernelType base)
  let some structName := ty.getAppFn.constName?
    | throwError "expected structure type for {base}, got {ty}"
  let env ← getEnv
  -- Kernel replay omits elaborator structure metadata. Read the constructor
  -- telescope and construct a kernel projection, never a candidate accessor.
  let some (.inductInfo ind) := env.find? structName
    | throwError "expected an inductive record"
  let [ctor] := ind.ctors | throwError "expected a single constructor"
  let info ← getConstInfo ctor
  let mut ty := info.type
  for i in [:info.type.getForallArity] do
    let .forallE n _ body _ := ty | throwError "invalid constructor"
    if i ≥ ind.numParams && n == fieldName then
      let proj := Expr.proj structName (i - ind.numParams) base
      Meta.checkWithKernel proj
      return proj
    ty := body
  throwError "structure {structName} has no field {fieldName}"

private def inspectSemSpec (env : Environment) (sSemName : Name) : MetaM SemSpecView := do
  let some (.defnInfo d) := env.find? sSemName
    | throwError "semantic opcode spec {sSemName} must be a definition"
  unless d.levelParams.isEmpty && d.safety == .safe do
    throwError "semantic opcode spec {sSemName} must be closed and safe"
  let base := mkConst sSemName
  let paramFn ← projectStructField base `Param
  let tmFamily ← projectStructField base `tmFamily
  let inFn ← projectStructField base `In
  let outFn ← projectStructField base `Out
  let fitsFn ← projectStructField base `fits
  let encInFn ← projectStructField base `encIn
  let encOutOpt ← projectStructField base `encOutOpt
  let opIdFn ← projectStructField base `opId
  -- Infer `Op` domain from `tmFamily : (o : Op) → ...`
  let tmTy ← kernelWhnf (← kernelType tmFamily)
  let .forallE _ opType _ _ := tmTy
    | throwError "tmFamily of {sSemName} must be a function over an opcode index type"
  let opTypeWhnf ← kernelWhnf opType
  let (keys, isFinMode) ←
    if opTypeWhnf.isAppOfArity ``Fin 1 then
      let n ← evalNatExpr opTypeWhnf.appArg!
      if n == 0 then
        throwError "Fin 0 opcode table is empty in {sSemName}"
      let mut ks : List (String × Expr) := []
      for i in [0:n] do
        -- No typeclass extensions are loaded in the independent checker.
        let lt := mkApp2 (mkConst ``Nat.lt) (mkNatLit i) (mkNatLit n)
        let dec := mkApp2 (mkConst ``Nat.decLt) (mkNatLit i) (mkNatLit n)
        let hLt := mkApp3 (mkConst ``of_decide_eq_true) lt dec
          (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
        let finVal := mkApp3 (mkConst ``Fin.mk) (mkNatLit n) (mkNatLit i) hLt
        Meta.checkWithKernel finVal
        ks := ks ++ [(toString i, finVal)]
      pure (ks, true)
    else
      let some indName := opTypeWhnf.getAppFn.constName?
        | throwError "opcode index type in {sSemName} must be a closed nullary inductive or Fin N"
      let some (.inductInfo indVal) := env.find? indName
        | throwError "opcode index type {indName} is not an inductive type"
      unless indVal.numParams == 0 && indVal.numIndices == 0 && !indVal.ctors.isEmpty do
        throwError "inductive opcode type {indName} must have 0 params, 0 indices, and ≥ 1 constructor"
      let mut ks : List (String × Expr) := []
      for ctorName in indVal.ctors do
        let some (.ctorInfo cval) := env.find? ctorName
          | throwError "missing constructor {ctorName}"
        unless cval.numFields == 0 do
          throwError "constructor {ctorName} of {indName} is not nullary ({cval.numFields} fields)"
        ks := ks ++ [(ctorName.toString, mkConst ctorName)]
      pure (ks, false)
  -- Evaluate `opId` for every key and verify non-emptiness + injectivity
  let mut opIds : List (String × String) := []
  let mut seenIds : Std.HashSet String := {}
  for (kLabel, kExpr) in keys do
    let idExpr := mkApp opIdFn kExpr
    Meta.checkWithKernel idExpr
    unless ← kernelEq (← kernelType idExpr) (mkConst ``String) do
      throwError "opId must return String"
    let idStr ← evalStringExpr idExpr
    if idStr.isEmpty then
      throwError "empty opId for opcode key {kLabel} in {sSemName}"
    if seenIds.contains idStr then
      throwError "duplicate opId '{idStr}' in {sSemName} (injectivity violated)"
    seenIds := seenIds.insert idStr
    opIds := opIds ++ [(kLabel, idStr)]
  return {
    opType := opTypeWhnf
    keys, isFinMode, paramFn, tmFamily, inFn, outFn, fitsFn, encInFn, encOutOpt, opIdFn, opIds
  }

private structure HwSpecView where
  abiFn          : Expr
  scalarParamsFn : Expr
  launchCfgFn    : Expr

private def inspectHwSpec (env : Environment) (sHwName : Name) : MetaM HwSpecView := do
  let some (.defnInfo d) := env.find? sHwName
    | throwError "hardware opcode spec {sHwName} must be a definition"
  unless d.levelParams.isEmpty && d.safety == .safe do
    throwError "hardware opcode spec {sHwName} must be closed and safe"
  unless d.type.consumeMData.isAppOfArity ``HardwareOpcodeSpec 4 do
    throwError "expected HardwareOpcodeSpec"
  let base := mkConst sHwName
  let abiFn ← projectStructField base `abi
  let scalarParamsFn ← projectStructField base `scalarParams
  let launchCfgFn ← projectStructField base `launchCfg
  return { abiFn, scalarParamsFn, launchCfgFn }

private def backendExpr : BackendKind → Expr
  | .x86_64 => mkConst ``BackendKind.x86_64
  | .ptx    => mkConst ``BackendKind.ptx

private def trustedSemanticsExpr (env : Environment) : BackendKind → Except String Expr
  | .x86_64 =>
    if moduleOf? env ``SigabaNeo.Hardware.X86.x86Semantics == some `SigabaNeoHardware.X86 then
      .ok (mkConst ``SigabaNeo.Hardware.X86.x86Semantics)
    else
      .error "missing trusted x86Semantics from SigabaNeoHardware.X86"
  | .ptx =>
    let ptxName := `SigabaNeo.Hardware.PTX.ptxSemantics
    if moduleOf? env ptxName == some `SigabaNeoHardware.PTX then
      .ok (mkConst ptxName)
    else
      .error "trusted ptxSemantics from SigabaNeoHardware.PTX is not loaded"

/-! ### Main Isolated Audit Logic -/

private def strField (j : Json) (k : String) (default : String := "") : IO String := do
  match j.getObjVal? k with
  | .ok (.str s) => return s
  | .ok .null => return default
  | .error _ => return default
  | .ok other => throw <| IO.userError s!"expected string for {k}, got {other}"

private def verifyOpcodes (request : Json) : IO Json := do
  let reqField (k : String) := IO.ofExcept (request.getObjValAs? String k)
  let requestId ← reqField "requestId"
  let scope ← reqField "scope"
  let modName := (← reqField "module").toName
  let certName := (← reqField "cert").toName
  let sources := (← IO.ofExcept (request.getObjValAs? (Array String) "localModules")).map String.toName
  let approved := (← IO.ofExcept (request.getObjValAs? (Array String) "approvedModules")).map String.toName
  let opcodeSpecStr ← strField request "opcodeSpecConst"
  let hwSpecStr ← strField request "hwSpecConst"
  let subModStr ← strField request "submissionModule"
  let subThmStr ← strField request "submissionTheorem"
  let compilerStr ← strField request "compilerConst"
  let protocolStr ← strField request "protocolConst"
  let expectedProbStr ← strField request "problem"
  let expectedProbModStr ← strField request "problemModule"

  let identity := [
    ("requestId", toJson requestId),
    ("scope", toJson scope),
    ("module", toJson modName.toString),
    ("cert", toJson certName.toString)
  ]
  let reject (phase message : String) := Json.mkObj <| identity ++
    [("verdict", Json.str "rejected"), ("phase", toJson phase), ("diagnostic", toJson message)]

  unless ["opcodes_symbolic", "opcodes_profile", "submission_bound", "approved_submission_bound"].contains scope do
    return reject "binding" s!"unsupported audit scope: {scope}"

  let env ← importModules #[{ module := modName }] {} (loadExts := false)
  let mut replay := #[]
  let mut loaded := #[]
  for m in env.header.moduleNames do
    let path := (← findOLean m).toString
    let isLocal := path.startsWith "/modules/"
    if path.startsWith "/libroot/SigabaNeo/" && !(m == `SigabaNeo ||
        (`SigabaNeo.Trusted).isPrefixOf m || m == `SigabaNeo.Standings ||
        m.getRoot == `SigabaNeoStd || m.getRoot == `SigabaNeoDSL) then
      return reject "ownership" s!"unexpected module in the Core installation: {m}"
    if path.startsWith "/libroot/SigabaNeoHardware/" && !(m == `SigabaNeoHardware ||
        m.getRoot == `SigabaNeoHardware || m.getRoot == `Lachesis ||
        m.getRoot == `Model || m.getRoot == `Front || m.getRoot == `Tools ||
        m.getRoot == `Proofs || m.getRoot == `FloatLib) then
      return reject "ownership" s!"unexpected module in the Hardware installation: {m}"
    if (path.startsWith "/libroot/x86/") != ([`X86, `Prelude, `Elf].contains m.getRoot) ||
        (path.startsWith "/libroot/x86proofs/") != (m.getRoot == `X86Proofs) then
      return reject "ownership" s!"unexpected owner of x86 model module: {m}"
    if isLocal then loaded := loaded.push m
    if isLocal || m.getRoot == `SigabaNeoStd || m.getRoot == `SigabaNeoDSL ||
        m == `SigabaNeo.Standings then
      replay := replay.push m

  unless loaded.size == sources.size && sources.all loaded.contains && replay.contains modName do
    return reject "ownership" "imported modules differ from the selected source closure"

  let locals := NameSet.ofList loaded.toList
  let issues := forbiddenCode env locals
  unless issues.isEmpty do
    return reject "replay" (String.intercalate "\n" (issues.take 10).toList)

  -- Verify trusted vocabulary ownership
  unless moduleOf? env ``SigabaNeo.Hardware.DetEquiv == some `SigabaNeoHardware.Equiv &&
      moduleOf? env ``SigabaNeo.Hardware.RandEquiv == some `SigabaNeoHardware.Equiv &&
      moduleOf? env ``SigabaNeo.Hardware.AuthorizedProfile == some `SigabaNeoHardware.Equiv &&
      moduleOf? env ``SigabaNeo.Hardware.OpcodeAuditCert == some `SigabaNeoHardware.Equiv do
    return reject "binding" "missing trusted hardware equivalence vocabulary"

  -- Replay all local and standard library modules in a fresh kernel environment
  let checked ← try replayModules env replay
    catch e => return reject "replay" s!"kernel replay failed: {e}"

  -- Validate certificate declaration
  unless moduleOf? env certName == some modName do
    return reject "binding" s!"certificate {certName} is not declared by {modName}"
  let some (.defnInfo certInfo) := checked.find? certName
    | return reject "binding" s!"certificate {certName} must be a definition"
  unless certInfo.levelParams.isEmpty && certInfo.safety == .safe &&
      certInfo.type.consumeMData.isConstOf ``SigabaNeo.Hardware.OpcodeAuditCert do
    return reject "binding" s!"certificate {certName} must be a closed safe OpcodeAuditCert"

  let cert ← try runMeta checked (evalOpcodeAuditCertExpr (mkConst certName))
    catch e => return reject "binding" s!"failed to evaluate certificate {certName}: {e}"
  if cert.entries.isEmpty then
    return reject "binding" "certificate contains zero opcode entries"

  -- Check optional/required two-tier spec binding
  let isBound := scope == "submission_bound" || scope == "approved_submission_bound"
  let hasSpecs := !opcodeSpecStr.isEmpty || !hwSpecStr.isEmpty
  if isBound && (opcodeSpecStr.isEmpty || hwSpecStr.isEmpty) then
    return reject "binding" s!"scope {scope} requires --opcode-spec-const and --hw-spec-const"
  if hasSpecs && (opcodeSpecStr.isEmpty || hwSpecStr.isEmpty) then
    return reject "binding" "both --opcode-spec-const and --hw-spec-const must be supplied together"

  let mut axiomRoots : Array Name := #[certName]
  let mut specPair : Option (Name × SemSpecView × Name × HwSpecView) := none
  if hasSpecs then
    let sSemName := opcodeSpecStr.toName
    let sHwName := hwSpecStr.toName
    let some sSemMod := moduleOf? env sSemName
      | return reject "binding" s!"missing --opcode-spec-const {sSemName}"
    let some sHwMod := moduleOf? env sHwName
      | return reject "binding" s!"missing --hw-spec-const {sHwName}"
    unless locals.contains sSemMod && locals.contains sHwMod do
      return reject "ownership" "specifications must be owned by local modules"
    let pureModules := localClosure env sSemMod locals
    for m in loaded do
      if pureModules.contains m then
        let some idx := env.getModuleIdx? m | return reject "ownership" "unknown module"
        for dep in env.header.moduleData[idx.toNat]!.imports do
          if [`SigabaNeoHardware, `Front, `Model, `FloatLib, `X86, `Prelude, `Elf,
              `X86Proofs].contains dep.module.getRoot then
            return reject "ownership" s!"hardware import in semantic specification closure: {m}"
    if sSemMod == modName then
      return reject "ownership" s!"--opcode-spec-const {sSemName} must be declared outside audit module {modName}"
    if sHwMod == modName then
      return reject "ownership" s!"--hw-spec-const {sHwName} must be declared outside audit module {modName}"
    let semView ← try runMeta checked (inspectSemSpec checked sSemName)
      catch e => return reject "binding" s!"invalid --opcode-spec-const {sSemName}: {e}"
    let hwView ← try runMeta checked (inspectHwSpec checked sHwName)
      catch e => return reject "binding" s!"invalid --hw-spec-const {sHwName}: {e}"
    specPair := some (sSemName, semView, sHwName, hwView)
    axiomRoots := axiomRoots.push sSemName |>.push sHwName

  -- Submission & approval binding for submission_bound / approved_submission_bound
  let mut submissionJson : Option Json := none
  if isBound then
    if subModStr.isEmpty || subThmStr.isEmpty || compilerStr.isEmpty || protocolStr.isEmpty then
      return reject "binding" s!"scope {scope} requires submissionModule, submissionTheorem, compilerConst, and protocolConst"
    unless moduleOf? env `SigabaNeo.Submission.Goal == some `SigabaNeo.Trusted.Submission &&
        moduleOf? env `SigabaNeo.Submission == some `SigabaNeo.Trusted.Submission &&
        moduleOf? env `SigabaNeo.Registry.of == some `SigabaNeo.Trusted.Assumption do
      return reject "binding" "missing trusted submission vocabulary"
    let subMod := subModStr.toName
    let subThm := subThmStr.toName
    let compName := compilerStr.toName
    let protName := protocolStr.toName
    let some compMod := moduleOf? env compName
      | return reject "binding" s!"missing --compiler-const {compName}"
    let some protMod := moduleOf? env protName
      | return reject "binding" s!"missing --protocol-const {protName}"
    let subClosure := localClosure env subMod locals
    unless [compMod, protMod, (moduleOf? env opcodeSpecStr.toName).getD .anonymous].all
        subClosure.contains do
      return reject "ownership" "compiler, protocol and semantic spec must belong to submission"
    if compMod == modName then
      return reject "ownership" s!"--compiler-const {compName} must be declared outside audit module {modName}"
    if protMod == modName then
      return reject "ownership" s!"--protocol-const {protName} must be declared outside audit module {modName}"
    let (probName, probOwner, implExpr) ← match bindSubmission env subMod subThm with
      | .ok triple => pure triple
      | .error msg => return reject "binding" msg
    if scope == "approved_submission_bound" then
      let expectedProb := expectedProbStr.toName
      let expectedOwner := expectedProbModStr.toName
      if probName != expectedProb || probOwner != expectedOwner then
        return reject "approval" s!"expected {expectedProb} in {expectedOwner}, found {probName} in {probOwner}"
      let actual := localClosure env probOwner locals
      unless approved.contains probOwner && !approved.contains subMod && !approved.contains modName &&
          actual.size == approved.size && approved.all actual.contains do
        return reject "approval" "loaded problem closure differs from the approved source closure"
    -- Verify `submission.data.impl ≡ C S_sem.tmFamily P`
    let some (_, semView, _, _) := specPair
      | return reject "binding" "internal: missing semantic spec for submission binding"
    let expectedImpl := mkApp2 (mkConst compName) semView.tmFamily (mkConst protName)
    let implEq ← try runMeta checked do
        Meta.checkWithKernel expectedImpl
        kernelEq implExpr expectedImpl
      catch e => return reject "binding" s!"failed comparing submission.data.impl with {compName} S_sem.tmFamily {protName}: {e}"
    unless implEq do
      return reject "binding" s!"submission.data.impl is not definitionally equal to {compName} S_sem.tmFamily {protName}"
    axiomRoots := axiomRoots.push subThm |>.push compName |>.push protName
    submissionJson := some (Json.mkObj [
      ("module", toJson subMod.toString),
      ("theorem", toJson subThm.toString),
      ("problem", toJson probName.toString),
      ("problemModule", toJson probOwner.toString)
    ])

  -- Check every opcode entry
  let mut emittedOpcodes : Array Json := #[]
  let mut coveredKeys : Std.HashSet String := {}
  let mut seenOpBackend : Std.HashSet (String × String) := {}
  for entry in cert.entries do
    if entry.opId.isEmpty then
      return reject "binding" "opcode entry has empty opId"
    let bkStr := backendKindStr entry.backend
    if seenOpBackend.contains (entry.opId, bkStr) then
      return reject "binding" s!"duplicate certificate entry for ({entry.opId}, {bkStr})"
    seenOpBackend := seenOpBackend.insert (entry.opId, bkStr)

    let trustedSem ← match trustedSemanticsExpr checked entry.backend with
      | .ok e => pure e
      | .error msg => return reject "binding" msg

    let some (.thmInfo ci) := checked.find? entry.equivTheorem
      | return reject "binding" s!"missing equivalence theorem {entry.equivTheorem}"
    unless ci.levelParams.isEmpty do
      return reject "binding" s!"equivalence theorem {entry.equivTheorem} must be universe-monomorphic"
    let equivTy := ci.type.consumeMData
    let expectedHead := match entry.kind with
      | .det => ``SigabaNeo.Hardware.DetEquiv
      | .rand => ``SigabaNeo.Hardware.RandEquiv
    -- Inspect head without unfolding DetEquiv/RandEquiv
    unless equivTy.getAppFn.isConstOf expectedHead && equivTy.getAppArgs.size == 15 do
      return reject "binding" s!"theorem {entry.equivTheorem} must have type {expectedHead} (...)"
    let args := equivTy.getAppArgs
    let paramTy     := args[0]!
    let inFn        := args[1]!
    let outFn       := args[2]!
    let _progTy     := args[3]!
    let semArg      := args[4]!
    let fitsArg     := args[5]!
    let tmArg       := args[6]!
    let encInArg    := args[7]!
    let encOutArg   := args[8]!
    let _encInInj   := args[9]!
    let _encOutInj  := args[10]!
    let abiArg      := args[11]!
    let scalarArg   := args[12]!
    let launchArg   := args[13]!
    let artArg      := args[14]!

    -- Reject candidate-supplied RelationalSemantics
    let semOk ← try runMeta checked (kernelEq semArg trustedSem)
      catch _ => pure false
    unless semOk do
      return reject "binding" s!"theorem {entry.equivTheorem} does not use trusted {bkStr} semantics"

    -- Evaluate BackendArtifact directly from the replayed proof term
    let art ← try runMeta checked (evalBackendArtifactExpr artArg)
      catch e => return reject "binding" s!"cannot evaluate BackendArtifact in {entry.equivTheorem}: {e}"
    unless art.kind == entry.backend do
      return reject "binding" s!"artifact backend mismatch in {entry.equivTheorem}"
    if art.symbol.isEmpty then
      return reject "binding" s!"empty symbol in {entry.equivTheorem}"
    let payloadSha := sha256Hex art.payload

    -- Two-tier spec binding check for this entry
    let mut finalOpId := entry.opId
    if let some (_, semView, _, hwView) := specPair then
      let kLabel ←
        if semView.isFinMode then
          match entry.specKeyIndex with
          | some idx => pure (toString idx)
          | none => return reject "binding" s!"entry {entry.opId} missing specKeyIndex for Fin-indexed S_sem"
        else
          match entry.specKeyName with
          | some kn => pure kn.toString
          | none => return reject "binding" s!"entry {entry.opId} missing specKeyName for inductive S_sem"
      let some (_, kExpr) := semView.keys.find? (fun p => p.1 == kLabel)
        | return reject "binding" s!"entry {entry.opId} references unknown S_sem key {kLabel}"
      let some (_, specOpId) := semView.opIds.find? (fun p => p.1 == kLabel)
        | return reject "binding" s!"missing opId for S_sem key {kLabel}"
      if entry.opId != specOpId then
        return reject "binding" s!"entry opId '{entry.opId}' disagrees with S_sem.opId '{specOpId}' for key {kLabel}"
      finalOpId := specOpId
      coveredKeys := coveredKeys.insert kLabel

      let bindOk : Except String Unit ← try
        runMeta checked do
          let checkEq (what : String) (lhs rhs : Expr) : MetaM Unit := do
            Meta.checkWithKernel rhs
            unless (← kernelEq lhs rhs) do
              throwError "{what} mismatch for key {kLabel} in {entry.equivTheorem}"
          checkEq "Param" paramTy (mkApp semView.paramFn kExpr)
          checkEq "In" inFn (mkApp semView.inFn kExpr)
          checkEq "Out" outFn (mkApp semView.outFn kExpr)
          checkEq "fits" fitsArg (mkApp semView.fitsFn kExpr)
          checkEq "tm" tmArg (mkApp semView.tmFamily kExpr)
          checkEq "encIn" encInArg (mkApp semView.encInFn kExpr)
          let expectedEncOut ← withLocalDeclD `p paramTy fun p => do
            let outP := mkApp outFn p
            match entry.kind with
            | .det =>
              withLocalDeclD `y outP fun y => do
                let body := mkApp3 semView.encOutOpt kExpr p (mkApp2 (mkConst ``Option.some [0]) outP y)
                mkLambdaFVars #[p, y] body
            | .rand =>
              let outcomeP := mkApp (mkConst ``SigabaNeo.Hardware.OpcodeOutcome) outP
              withLocalDeclD `o outcomeP fun o => do
                let body := mkApp3 semView.encOutOpt kExpr p (mkApp2 (mkConst ``SigabaNeo.Hardware.OpcodeOutcome.toOption) outP o)
                mkLambdaFVars #[p, o] body
          checkEq "encOut/encOutcome" encOutArg expectedEncOut
          let bkExpr := backendExpr entry.backend
          checkEq "abi" abiArg (mkApp2 hwView.abiFn kExpr bkExpr)
          checkEq "scalarParams" scalarArg (mkApp2 hwView.scalarParamsFn kExpr bkExpr)
          checkEq "launchCfg" launchArg (mkApp2 hwView.launchCfgFn kExpr bkExpr)
        pure (.ok ())
      catch e => pure (.error s!"{e}")
      if let .error err := bindOk then
        return reject "binding" err

    -- Profile witness checks
    if scope != "opcodes_symbolic" && entry.profiles.isEmpty then
      return reject "binding" s!"entry {finalOpId} requires at least one concrete AuthorizedProfile witness in scope {scope}"

    let expectedProfTy := mkAppN (mkConst ``SigabaNeo.Hardware.AuthorizedProfile)
      #[paramTy, inFn, outFn, fitsArg, abiArg, scalarArg, launchArg]
    let mut emittedProfiles : Array Json := #[]
    for profName in entry.profiles do
      let some (.defnInfo pInfo) := checked.find? profName
        | return reject "binding" s!"profile witness {profName} must be a definition"
      unless pInfo.levelParams.isEmpty && pInfo.safety == .safe do
        return reject "binding" s!"profile witness {profName} must be closed and safe"
      let tyOk ← try runMeta checked (kernelEq pInfo.type expectedProfTy)
        catch _ => pure false
      unless tyOk do
        return reject "binding" s!"profile witness {profName} type does not match {entry.equivTheorem}"
      let profJson ← try
        runMeta checked do
          let val ← kernelWhnf (mkConst profName)
          let fn := val.getAppFn
          let pargs := val.getAppArgs
          if fn.isConstOf ``AuthorizedProfile.exact && pargs.size == 12 then
            let spec ← evalExactProfileSpecExpr pargs[7]!
            unless spec.inSizes.length == spec.numInputs &&
                spec.outSizes.length == spec.numOutputs &&
                spec.inAligns.length == spec.numInputs &&
                spec.outAligns.length == spec.numOutputs do
              throwError "exact profile {profName} list lengths disagree with numInputs/numOutputs"
            match entry.backend, spec.ptxLaunch with
            | .x86_64, some _ => throwError "x86_64 profile {profName} must not set ptxLaunch"
            | .ptx, none => throwError "ptx profile {profName} must set ptxLaunch"
            | _, _ => pure ()
            return exactProfileToJson spec
          else if fn.isConstOf ``AuthorizedProfile.tileRange && pargs.size == 10 then
            let spec ← evalTileRangeProfileSpecExpr pargs[7]!
            unless spec.minStart ≤ spec.maxStart && 1 ≤ spec.minLen && spec.minLen ≤ spec.maxLen do
              throwError "tile_range profile {profName} has empty range"
            unless spec.inSizes.length == spec.numInputs &&
                spec.outSizes.length == spec.numOutputs &&
                spec.inAligns.length == spec.numInputs &&
                spec.outAligns.length == spec.numOutputs do
              throwError "tile_range profile {profName} list lengths disagree with numInputs/numOutputs"
            match entry.backend, spec.ptxLaunch with
            | .x86_64, some _ => throwError "x86_64 profile {profName} must not set ptxLaunch"
            | .ptx, none => throwError "ptx profile {profName} must set ptxLaunch"
            | _, _ => pure ()
            return tileRangeProfileToJson spec
          else
            throwError "profile witness {profName} did not reduce to AuthorizedProfile.exact or .tileRange"
      catch e => return reject "binding" s!"invalid profile witness {profName}: {e}"
      emittedProfiles := emittedProfiles.push profJson
      axiomRoots := axiomRoots.push profName

    axiomRoots := axiomRoots.push entry.equivTheorem
    emittedOpcodes := emittedOpcodes.push (Json.mkObj [
      ("opId", toJson finalOpId),
      ("backend", toJson bkStr),
      ("symbol", toJson art.symbol),
      ("payloadSha256", toJson payloadSha),
      ("abiVersion", toJson (1 : Nat)),
      ("authorizedProfiles", Json.arr emittedProfiles)
    ])

  -- Complete table coverage check when S_sem is present
  if let some (_, semView, _, _) := specPair then
    for (kLabel, _) in semView.keys do
      unless coveredKeys.contains kLabel do
        return reject "binding" s!"incomplete opcode table coverage: missing audited entry for key {kLabel}"

  -- Standard axiom check on every proof, profile witness, and binding root
  let mut axioms : NameSet := {}
  for n in axiomRoots do
    unless checked.contains n do
      return reject "replay" s!"missing replayed declaration {n}"
    for ax in ← proofAxioms checked n do
      unless standardAxioms.contains ax do
        return reject "axioms" s!"{n} depends on non-standard axiom {ax}"
      axioms := axioms.insert ax

  let mut fields := identity ++ [
    ("verdict", Json.str "verified"),
    ("replayedModules", toJson replay.size),
    ("replayed", toJson (replay.map Name.toString)),
    ("axioms", toJson ((axioms.toArray.qsort Name.lt).map Name.toString)),
    ("opcodes", Json.arr emittedOpcodes)
  ]
  if let some sub := submissionJson then
    fields := fields ++ [("submission", sub)]
  return Json.mkObj fields

/-- Independent opcode equivalence audit command run inside Bubblewrap with `loadExts := false`. -/
elab "#sigaba_verify_opcodes" : command => do
  let request ← IO.ofExcept (Json.parse (← IO.FS.readFile "/request.json"))
  let result ← verifyOpcodes request
  IO.FS.writeFile "/out/result.json" (result.compress ++ "\n")

end SigabaNeo.Hardware.Audit
