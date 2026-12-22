import SigabaNeo.Trusted.Machine
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Domain-Agnostic Hardware Equivalence Vocabulary (ABI v1)

Defines the unified contiguous multi-view ABI (`AbiLayout`), trusted ISA backend kinds
(`BackendKind`, `BackendArtifact`, `PtxLaunchConfig`), relational ISA semantics
(`RelationalSemantics`), deterministic and randomized opcode equivalence (`DetEquiv`,
`RandEquiv`), and structured certificate/profile descriptors verified by `Audit.lean`.
-/

namespace SigabaNeo.Hardware

open scoped BigOperators

/-- Power-of-two predicate on natural numbers. -/
def isPowerOfTwoProp (n : ℕ) : Prop :=
  ∃ k : ℕ, n = 2 ^ k

/-- Supported trusted ISA backends. `Audit.lean` reconstructs semantics from this closed enum,
    never from a candidate-supplied `RelationalSemantics` function. -/
inductive BackendKind where
  | x86_64
  | ptx
  deriving DecidableEq, Repr

/-- Pinned native artifact. Digest is never a separate unverified field; `Audit.lean`
    extracts `payload` directly from the replayed kernel term and hashes those exact bytes. -/
structure BackendArtifact where
  kind    : BackendKind
  symbol  : String
  payload : ByteArray
  deriving DecidableEq

/-- Launch geometry for a PTX entry point (ignored / `none` for x86-64). -/
structure PtxLaunchConfig where
  gridX       : UInt32
  gridY       : UInt32
  gridZ       : UInt32
  blockX      : UInt32
  blockY      : UInt32
  blockZ      : UInt32
  sharedBytes : UInt32
  cooperative : Bool := false
  deriving DecidableEq, Repr

/-- Distinguishes algorithmic abort from ABI decode failure (`Option.none`). -/
inductive OpcodeOutcome (α : Type) where
  | ok (val : α)
  | abort
  deriving DecidableEq, Repr

/-- Canonical projection from `OpcodeOutcome` to `Option` for binding against
    hardware-independent semantic opcode specs (`S_sem.encOutOpt`). -/
def OpcodeOutcome.toOption {α : Type} : OpcodeOutcome α → Option α
  | .ok val => some val
  | .abort => none

theorem OpcodeOutcome.toOption_injective {α : Type} :
    Function.Injective (@OpcodeOutcome.toOption α) := by
  intro a b h
  cases a <;> cases b <;> simp [OpcodeOutcome.toOption] at h ⊢
  exact h

/-- Contiguous multi-view byte ABI (ABI v1) for one opcode at static parameter `p`. -/
structure AbiLayout (In Out : Type) where
  abiVersion     : ℕ := 1
  numInputs      : ℕ
  numOutputs     : ℕ
  paramCount     : ℕ
  inSizes        : Fin numInputs → ℕ
  outSizes       : Fin numOutputs → ℕ
  inAligns       : Fin numInputs → ℕ
  outAligns      : Fin numOutputs → ℕ
  scratchBytes   : ℕ
  coinBytes      : ℕ
  allowedAliases : List (Fin numInputs × Fin numOutputs) := []
  aligns_valid   : (∀ i, 8 ≤ inAligns i ∧ inAligns i ≤ 4096 ∧ isPowerOfTwoProp (inAligns i)) ∧
                   (∀ j, 8 ≤ outAligns j ∧ outAligns j ≤ 4096 ∧ isPowerOfTwoProp (outAligns j))
  aliases_compat : ∀ pair ∈ allowedAliases,
                     inSizes pair.1 = outSizes pair.2 ∧ inAligns pair.1 = outAligns pair.2
  /-- Constructive padded footprint bound covering every region, worst-case alignment padding,
      16-byte view descriptors, `paramCount * 8` scalar parameters, 1 MiB stack/status reserve,
      and 64 MiB code/rodata image cap (enforced by `decode`). `X86.lean` and `PTX.lean` prove
      `exists_admissible_layout` directly from `aligns_valid` and `footprint_fits`. -/
  footprint_fits :
    (∑ i, (inSizes i + inAligns i)) + (∑ j, (outSizes j + outAligns j)) +
    (numInputs + numOutputs) * 16 + paramCount * 8 + scratchBytes + coinBytes +
    (68 * 1024 * 1024) < 2 ^ 47
  encodeIn       : In → (Fin numInputs → ByteArray)
  encodeIn_len   : ∀ x i, (encodeIn x i).size = inSizes i
  encodeIn_inj   : Function.Injective encodeIn
  encodeOut      : Out → (Fin numOutputs → ByteArray)
  encodeOut_len  : ∀ y j, (encodeOut y j).size = outSizes j
  decodeVal      : (Fin numOutputs → ByteArray) → Option Out
  decode_encode  : ∀ y, decodeVal (encodeOut y) = some y

/-- Trusted relational ISA semantics (instantiated only by `x86Semantics` and `ptxSemantics`).
    `Terminates` asserts that for every admissible initial memory layout respecting
    `(inAligns, outAligns, allowedAliases)`, arbitrary initial scratch/stack contents, and
    every allowed ISA execution:
      1. At least one admissible terminating execution exists;
      2. Every allowed execution terminates safely (no OOB access, no RW/WW data race, no
         callee-saved clobber) with framing outside `(outViews, scratch, status, local stack)`;
      3. Every allowed execution produces the exact observable `(status, outViews)`. -/
structure RelationalSemantics (Prog : Type) where
  decode     : BackendArtifact → Option Prog
  Terminates : Prog → (launch : Option PtxLaunchConfig) → (params : List UInt64) →
    (numIn numOut : ℕ) →
    (inViews : Fin numIn → ByteArray) →
    (inAligns : Fin numIn → ℕ) →
    (coins : ByteArray) →
    (outSizes : Fin numOut → ℕ) →
    (outAligns : Fin numOut → ℕ) →
    (scratchBytes : ℕ) →
    (allowedAliases : List (Fin numIn × Fin numOut)) →
    (status : UInt32) →
    (outViews : Fin numOut → ByteArray) → Prop

/-! ### Uniform Fair-Coin Byte Buffers -/

/-- Convert a fixed-length byte function `Fin n → Fin 256` into a `ByteArray`. -/
def bytesOfFn {n : ℕ} (f : Fin n → Fin 256) : ByteArray :=
  ByteArray.mk (Array.ofFn fun i => UInt8.ofNat (f i).val)

@[simp] theorem bytesOfFn_size {n : ℕ} (f : Fin n → Fin 256) :
    (bytesOfFn f).size = n := by
  simp [bytesOfFn, ByteArray.size]

theorem bytesOfFn_injective {n : ℕ} : Function.Injective (@bytesOfFn n) := by
  intro f g h
  funext i
  have hget : (bytesOfFn f).data[i.val]? = (bytesOfFn g).data[i.val]? := by
    rw [h]
  simp only [bytesOfFn, Array.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
  have hnat : (UInt8.ofNat (f i).val).toNat = (UInt8.ofNat (g i).val).toNat := by
    rw [hget]
  simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (f i).isLt, Nat.mod_eq_of_lt (g i).isLt] at hnat
  exact Fin.ext hnat

theorem bytesOfFn_surjective {n : ℕ} (b : ByteArray) (hb : b.size = n) :
    ∃ f : Fin n → Fin 256, bytesOfFn f = b := by
  have hdsz : b.data.size = n := hb
  refine ⟨fun i => ⟨(b.data[i.val]'(hdsz ▸ i.isLt)).toNat, (b.data[i.val]'(hdsz ▸ i.isLt)).toNat_lt⟩, ?_⟩
  cases b with
  | mk data =>
    simp only [bytesOfFn, ByteArray.mk.injEq]
    apply Array.ext
    · simpa [Array.size_ofFn] using hdsz.symm
    · intro i h1 h2
      simp [Array.getElem_ofFn]

/-- Uniform distribution over `Fin n → Fin 256`. -/
noncomputable def uniformByteFn (n : ℕ) : PMF (Fin n → Fin 256) :=
  PMF.ofFintype (fun _ => ((256 : ENNReal) ^ n)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin]
    simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hne : ((256 : ENNReal) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    have htop : ((256 : ENNReal) ^ n) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    exact ENNReal.mul_inv_cancel hne htop)

/-- Uniform distribution over `n`-byte coin buffers (`8 * n` fair bits, LSB-first within each byte). -/
noncomputable def uniformCoinBytes (n : ℕ) : PMF ByteArray :=
  (uniformByteFn n).map bytesOfFn

theorem uniformCoinBytes_apply {n : ℕ} (b : ByteArray) :
    uniformCoinBytes n b =
      if b.size = n then ((256 : ENNReal) ^ n)⁻¹ else 0 := by
  classical
  unfold uniformCoinBytes
  rw [PMF.map_apply]
  split_ifs with h
  · obtain ⟨f, rfl⟩ := bytesOfFn_surjective b h
    rw [tsum_eq_single f]
    · simp [uniformByteFn]
    · intro g hg
      have hne : bytesOfFn f ≠ bytesOfFn g := fun heq => hg (bytesOfFn_injective heq).symm
      simp [hne]
  · rw [tsum_eq_zero_iff]
    intro f
    have hne : b ≠ bytesOfFn f := by
      intro heq
      apply h
      rw [heq, bytesOfFn_size]
    simp [hne]

/-- Re-encoding `uniformCoinBytes` through any bijection on `Fin n → Fin 256` preserves the law. -/
theorem uniformCoinBytes_map_equiv {n : ℕ} (e : Equiv.Perm (Fin n → Fin 256))
    (g : ByteArray → ByteArray)
    (hg : ∀ f : Fin n → Fin 256, g (bytesOfFn f) = bytesOfFn (e f)) :
    (uniformCoinBytes n).map g = uniformCoinBytes n := by
  unfold uniformCoinBytes
  rw [PMF.map_comp]
  have hcomp : g ∘ bytesOfFn = bytesOfFn ∘ e := by
    funext f
    exact hg f
  rw [hcomp, ← PMF.map_comp]
  congr 1
  ext y
  rw [PMF.map_apply]
  rw [tsum_eq_single (e.symm y)]
  · simp [uniformByteFn]
  · intro x hx
    have hne : y ≠ e x := fun h => hx (by rw [h]; simp)
    simp [hne]

/-- Reordering bytes by any permutation preserves `uniformCoinBytes`. -/
theorem uniformCoinBytes_map_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (uniformCoinBytes n).map (fun b =>
      if h : b.size = n then
        bytesOfFn (fun i =>
          let byte := b.data[(σ i).val]'(h ▸ (σ i).isLt)
          ⟨byte.toNat, byte.toNat_lt⟩)
      else b) = uniformCoinBytes n := by
  let e : Equiv.Perm (Fin n → Fin 256) := (Equiv.arrowCongr σ (Equiv.refl (Fin 256))).symm
  refine uniformCoinBytes_map_equiv e _ (fun f => ?_)
  have hsz : (bytesOfFn f).size = n := bytesOfFn_size f
  rw [dite_eq_left hsz]
  congr 1
  funext i
  simp only [bytesOfFn, Array.getElem_ofFn, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (f (σ i)).isLt]
  rfl

/-! ### Safety and Opcode Equivalence Predicates -/

/-- Memory safety on arbitrary correctly sized raw input bytes (status 0, 1, or 2 = invalid input). -/
def RawMemSafe {Prog : Type} (sem : RelationalSemantics Prog) (prog : Prog)
    (launch : Option PtxLaunchConfig) (params : List UInt64)
    {In Out : Type} (abi : AbiLayout In Out) : Prop :=
  ∀ (inViews : Fin abi.numInputs → ByteArray) (r : ByteArray),
    (∀ i, (inViews i).size = abi.inSizes i) →
    r.size = abi.coinBytes →
    ∃ status outViews,
      (status = 0 ∨ status = 1 ∨ status = 2) ∧
      sem.Terminates prog launch params abi.numInputs abi.numOutputs
        inViews abi.inAligns r abi.outSizes abi.outAligns abi.scratchBytes
        abi.allowedAliases status outViews

/-- Deterministic opcode equivalence (`Prop` definition). -/
def DetEquiv {Param : Type} {In Out : Param → Type} {Prog : Type}
    (sem : RelationalSemantics Prog)
    (fits : Param → Prop)
    (tm : (p : Param) → SigabaNeo.Machine 0)
    (encIn : (p : Param) → In p → List Bool)
    (encOut : (p : Param) → Out p → List Bool)
    (encIn_inj : ∀ p, fits p → Function.Injective (encIn p))
    (encOut_inj : ∀ p, fits p → Function.Injective (encOut p))
    (abi : (p : Param) → AbiLayout (In p) (Out p))
    (scalarParams : Param → List UInt64)
    (launchCfg : Param → Option PtxLaunchConfig)
    (art : BackendArtifact) : Prop :=
  (∀ p, fits p → (tm p).Deterministic) ∧
  (∀ p, fits p → (abi p).coinBytes = 0) ∧
  (∀ p, fits p → (scalarParams p).length = (abi p).paramCount) ∧
  ∃ prog, sem.decode art = some prog ∧
    ∀ p, fits p →
      RawMemSafe sem prog (launchCfg p) (scalarParams p) (abi p) ∧
      ∀ x : In p,
        ∃ outViews y,
          sem.Terminates prog (launchCfg p) (scalarParams p) (abi p).numInputs (abi p).numOutputs
            ((abi p).encodeIn x) (abi p).inAligns ByteArray.empty (abi p).outSizes (abi p).outAligns
            (abi p).scratchBytes (abi p).allowedAliases 0 outViews ∧
          (abi p).decodeVal outViews = some y ∧
          (tm p).run (encIn p x) = PMF.pure (encOut p y)

/-- Randomized opcode equivalence (`Prop` definition — exact output PMF equality).
    Trusted status law: `status = 0` iff `.ok y`; `status = 1` iff `.abort`; fault `≥ 2` excluded
    on valid encoded inputs. -/
def RandEquiv {Param : Type} {In Out : Param → Type} {Prog : Type}
    (sem : RelationalSemantics Prog)
    (fits : Param → Prop)
    (tm : (p : Param) → SigabaNeo.Machine 0)
    (encIn : (p : Param) → In p → List Bool)
    (encOutcome : (p : Param) → OpcodeOutcome (Out p) → List Bool)
    (encIn_inj : ∀ p, fits p → Function.Injective (encIn p))
    (encOutcome_inj : ∀ p, fits p → Function.Injective (encOutcome p))
    (abi : (p : Param) → AbiLayout (In p) (Out p))
    (scalarParams : Param → List UInt64)
    (launchCfg : Param → Option PtxLaunchConfig)
    (art : BackendArtifact) : Prop :=
  (∀ p, fits p → (scalarParams p).length = (abi p).paramCount) ∧
  ∃ prog, sem.decode art = some prog ∧
    ∀ p, fits p →
      RawMemSafe sem prog (launchCfg p) (scalarParams p) (abi p) ∧
      ∀ x : In p,
        ∃ f : ByteArray → OpcodeOutcome (Out p),
          (∀ r : ByteArray, r.size = (abi p).coinBytes →
            ∃ status outViews,
              sem.Terminates prog (launchCfg p) (scalarParams p) (abi p).numInputs (abi p).numOutputs
                ((abi p).encodeIn x) (abi p).inAligns r (abi p).outSizes (abi p).outAligns
                (abi p).scratchBytes (abi p).allowedAliases status outViews ∧
              ((status = 0 ∧ ∃ y, (abi p).decodeVal outViews = some y ∧ f r = .ok y) ∨
               (status = 1 ∧ f r = .abort))) ∧
          (uniformCoinBytes (abi p).coinBytes).map (fun r => encOutcome p (f r)) =
            (tm p).run (encIn p x)

/-! ### Audit Certificate and Authorized Profile Structures -/

/-- Affine formula `base + startCoeff * start + lenCoeff * len` for `tile_range` profiles. -/
structure AffineFormula where
  base       : UInt64
  startCoeff : UInt64 := 0
  lenCoeff   : UInt64 := 0
  deriving DecidableEq, Repr

/-- Evaluate an affine formula in `ℕ`. -/
def AffineFormula.evalNat (f : AffineFormula) (start len : ℕ) : ℕ :=
  f.base.toNat + f.startCoeff.toNat * start + f.lenCoeff.toNat * len

/-- Evaluate an affine formula in `UInt64` (requires no overflow in proofs). -/
def AffineFormula.evalU64 (f : AffineFormula) (start len : ℕ) : UInt64 :=
  UInt64.ofNat (f.evalNat start len)

/-- Evaluate an affine formula in `UInt32`. -/
def AffineFormula.evalU32 (f : AffineFormula) (start len : ℕ) : UInt32 :=
  UInt32.ofNat (f.evalNat start len)

/-- Affine PTX launch geometry for a `tile_range` profile. -/
structure PtxLaunchAffine where
  gridX       : AffineFormula
  gridY       : AffineFormula
  gridZ       : AffineFormula
  blockX      : AffineFormula
  blockY      : AffineFormula
  blockZ      : AffineFormula
  sharedBytes : AffineFormula
  cooperative : Bool := false
  deriving DecidableEq, Repr

/-- Concrete evaluated ABI/launch metadata for an `"exact"` profile. -/
structure ExactProfileSpec where
  numInputs      : ℕ
  numOutputs     : ℕ
  allowedAliases : List (ℕ × ℕ)
  scalarParams   : List UInt64
  inSizes        : List ℕ
  outSizes       : List ℕ
  inAligns       : List ℕ
  outAligns      : List ℕ
  scratchBytes   : ℕ
  coinBytes      : ℕ
  ptxLaunch      : Option PtxLaunchConfig
  deriving DecidableEq, Repr

/-- Concrete evaluated metadata for a `"tile_range"` profile. -/
structure TileRangeProfileSpec where
  minStart       : ℕ
  maxStart       : ℕ
  minLen         : ℕ
  maxLen         : ℕ
  numInputs      : ℕ
  numOutputs     : ℕ
  allowedAliases : List (ℕ × ℕ)
  scalarParams   : List AffineFormula
  inSizes        : List AffineFormula
  outSizes       : List AffineFormula
  inAligns       : List ℕ
  outAligns      : List ℕ
  scratchBytes   : AffineFormula
  coinBytes      : AffineFormula
  ptxLaunch      : Option PtxLaunchAffine
  deriving DecidableEq, Repr

/-- Proposition asserting that an `AbiLayout`, `scalarParams`, and `launchCfg` at parameter `p`
    match the exact concrete metadata emitted into `audit-record.json`. -/
def MatchesExactSpec {In Out : Type}
    (abi : AbiLayout In Out) (params : List UInt64) (launch : Option PtxLaunchConfig)
    (spec : ExactProfileSpec) : Prop :=
  abi.abiVersion = 1 ∧
  abi.numInputs = spec.numInputs ∧
  abi.numOutputs = spec.numOutputs ∧
  abi.allowedAliases.map (fun a => (a.1.val, a.2.val)) = spec.allowedAliases ∧
  params = spec.scalarParams ∧
  (List.ofFn abi.inSizes) = spec.inSizes ∧
  (List.ofFn abi.outSizes) = spec.outSizes ∧
  (List.ofFn abi.inAligns) = spec.inAligns ∧
  (List.ofFn abi.outAligns) = spec.outAligns ∧
  abi.scratchBytes = spec.scratchBytes ∧
  abi.coinBytes = spec.coinBytes ∧
  launch = spec.ptxLaunch

/-- Proposition asserting that for every `(start, len) ∈ [minStart, maxStart] × [minLen, maxLen]`,
    `fits`, `Nonempty (In ...)`, and all ABI/launch fields match the affine `TileRangeProfileSpec`. -/
def MatchesTileRangeSpec {Param : Type} {In Out : Param → Type}
    (fits : Param → Prop)
    (abi : (p : Param) → AbiLayout (In p) (Out p))
    (scalarParams : Param → List UInt64)
    (launchCfg : Param → Option PtxLaunchConfig)
    (paramOf : ℕ → ℕ → Param)
    (spec : TileRangeProfileSpec) : Prop :=
  spec.minStart ≤ spec.maxStart ∧
  1 ≤ spec.minLen ∧ spec.minLen ≤ spec.maxLen ∧
  ∀ start len,
    spec.minStart ≤ start → start ≤ spec.maxStart →
    spec.minLen ≤ len → len ≤ spec.maxLen →
    let p := paramOf start len
    fits p ∧ Nonempty (In p) ∧
    (abi p).abiVersion = 1 ∧
    (abi p).numInputs = spec.numInputs ∧
    (abi p).numOutputs = spec.numOutputs ∧
    (abi p).allowedAliases.map (fun a => (a.1.val, a.2.val)) = spec.allowedAliases ∧
    scalarParams p = spec.scalarParams.map (fun f => f.evalU64 start len) ∧
    (List.ofFn (abi p).inSizes) = spec.inSizes.map (fun f => f.evalNat start len) ∧
    (List.ofFn (abi p).outSizes) = spec.outSizes.map (fun f => f.evalNat start len) ∧
    (List.ofFn (abi p).inAligns) = spec.inAligns ∧
    (List.ofFn (abi p).outAligns) = spec.outAligns ∧
    (abi p).scratchBytes = spec.scratchBytes.evalNat start len ∧
    (abi p).coinBytes = spec.coinBytes.evalNat start len ∧
    launchCfg p = spec.ptxLaunch.map (fun l => {
      gridX := l.gridX.evalU32 start len
      gridY := l.gridY.evalU32 start len
      gridZ := l.gridZ.evalU32 start len
      blockX := l.blockX.evalU32 start len
      blockY := l.blockY.evalU32 start len
      blockZ := l.blockZ.evalU32 start len
      sharedBytes := l.sharedBytes.evalU32 start len
      cooperative := l.cooperative
    })

/-- A kernel-checked authorized profile witness for one opcode. -/
inductive AuthorizedProfile {Param : Type} {In Out : Param → Type}
    (fits : Param → Prop)
    (abi : (p : Param) → AbiLayout (In p) (Out p))
    (scalarParams : Param → List UInt64)
    (launchCfg : Param → Option PtxLaunchConfig) where
  | exact
      (spec : ExactProfileSpec)
      (p : Param)
      (hFits : fits p)
      (hNonempty : Nonempty (In p))
      (hMatch : MatchesExactSpec (abi p) (scalarParams p) (launchCfg p) spec)
  | tileRange
      (spec : TileRangeProfileSpec)
      (paramOf : ℕ → ℕ → Param)
      (hMatch : MatchesTileRangeSpec fits abi scalarParams launchCfg paramOf spec)

/-- Hardware specification for one `(entry, backend)` pair, owned by `irs/<ir>/equiv/`.
    Provides the hardware ABI, scalar parameters, and PTX launch configuration over a
    pure semantic spec's `(Param, In, Out)`. -/
structure HardwareOpcodeSpec (Op : Type) (Param : Op → Type)
    (In Out : (o : Op) → Param o → Type) where
  abi          : (o : Op) → BackendKind → (p : Param o) → AbiLayout (In o p) (Out o p)
  scalarParams : (o : Op) → BackendKind → Param o → List UInt64
  launchCfg    : (o : Op) → BackendKind → Param o → Option PtxLaunchConfig

/-- Certificate entry kind distinguishing deterministic (`DetEquiv`) and randomized (`RandEquiv`). -/
inductive OpcodeCertKind where
  | det
  | rand
  deriving DecidableEq, Repr

/-- Top-level manifest of audited opcodes inspected by `Audit.lean`.
    Each entry names a top-level theorem constant proving `DetEquiv` or `RandEquiv`
    (with trusted `x86Semantics` or `ptxSemantics`), plus optional profile witness
    constants and optional IR-table key expression for `submission_bound` scopes. -/
structure AuditEntryRef where
  opId         : String
  backend      : BackendKind
  kind         : OpcodeCertKind
  equivTheorem : Lean.Name
  profiles     : List Lean.Name := []
  specKeyName  : Option Lean.Name := none
  specKeyIndex : Option Nat := none
  deriving DecidableEq, Repr

/-- Top-level certificate bundle referenced by `--cert C` in `sigaba verify-opcodes`. -/
structure OpcodeAuditCert where
  entries : List AuditEntryRef
  deriving DecidableEq, Repr

end SigabaNeo.Hardware
