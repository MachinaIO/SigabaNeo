import Front.Prog
import SigabaNeoHardware.Equiv

/-!
# PTX Relational Semantics via Lachesis (ABI v1)

Adapts Lachesis (`decodeKernelText`, `KDecoded`, `KLaunch`, `Prog.Safe`, `Exec.Admitted`,
`Exec.Race`, `Exec.Wrong`, `Exec.Faulty`) to `SigabaNeo.Hardware.RelationalSemantics`.

- Enforces the exact 6-parameter `.u64` ABI v1 PTX `.entry` signature:
  `(params_ptr, in_views_ptr, out_views_ptr, scratch_ptr, coins_ptr, status_ptr)`.
- Proves constructive layout non-vacuity (`exists_admissible_layout`) directly from
  `AbiLayout.aligns_valid`, `AbiLayout.aliases_compat`, and `AbiLayout.footprint_fits`,
  placing host allocations cleanly above Lachesis's generic windows (`2^45`).
- Enforces existence of an admissible complete Lachesis grid execution, universal `Prog.Safe`
  (covering RW/WW data-race freedom, undefined-behavior freedom, and hang freedom), read-only
  enforcement on `params`/`inViewsDesc`/`outViewsDesc`/non-aliased `inViews`/`coins`, framing
  outside writable allocations, and exact synchronized coherence-last readback of `(status, outViews)`.
-/

namespace SigabaNeo.Hardware.PTX

open SigabaNeo.Hardware
open Lachesis Lachesis.Front
open scoped BigOperators

/-! ### Decoded PTX Kernel Adapter -/

/-- Decoded PTX entry point validated against the 6 `.param .u64` ABI v1 signature
    and statelessness (no mutable module-level `.global` variables). -/
structure PtxProgram where
  symbol     : String
  text       : String
  decoded    : KDecoded
  hParams    : decoded.params.length = 6 ∧ ∀ v ∈ decoded.params, v.size = 8
  hNoGlobals : ∀ v ∈ decoded.V.vars, v.space ≠ .global

-- KDecoded retains byte sizes only. Inspect the parsed declaration too, since
-- a signed word, a double, or an eight-byte array can have the same size.
def validParams (text symbol : String) : Bool := Id.run do
  let some (.word ".version" :: .word _ :: .word ".target" :: ts) := lex text
    | return false
  let .ok tops := (targetsOf ts).bind topsOf | return false
  return tops.any fun
    | .entry nm ps _ _ => nm == symbol && ps.length == 6 && ps.all fun p =>
        p.space == "param" && p.ty == "u64" && p.vec == 1 &&
        match p.items with
        | [i] => i.dims.isEmpty && !i.ranged
        | _ => false
    | _ => false

/-- Decode a PTX `.entry` from a `BackendArtifact` using Lachesis's `decodeKernelText`
    and validate the 6-parameter `.u64` ABI v1 signature. -/
def decodePtx (art : BackendArtifact) : Option PtxProgram :=
  if art.kind ≠ .ptx then none
  else
    match String.fromUTF8? art.payload with
    | none => none
    | some text =>
      if !validParams text art.symbol then none else
      match decodeKernelText text (some art.symbol) with
      | .error _ => none
      | .ok d =>
        if hLen : d.params.length = 6 then
          if hSz : ∀ v ∈ d.params, v.size = 8 then
            if hGlob : ∀ v ∈ d.V.vars, v.space ≠ .global then
              some {
                symbol := art.symbol
                text := text
                decoded := d
                hParams := ⟨hLen, hSz⟩
                hNoGlobals := hGlob
              }
            else none
          else none
        else none

/-- Separate parsing and signature checks from the byte-level artifact wrapper. -/
theorem decodePtx_of_parse (p : PtxProgram)
    (signature : validParams p.text p.symbol = true)
    (parsed : decodeKernelText p.text (some p.symbol) = .ok p.decoded) :
    decodePtx ⟨.ptx, p.symbol, p.text.toUTF8⟩ = some p := by
  have utf : String.fromUTF8? p.text.toByteArray = some p.text := by
    unfold String.fromUTF8?
    rw [dite_eq_left p.text.isValidUTF8]
    rfl
  simp [decodePtx, utf, signature, parsed, p.hParams.1]
  exact ⟨p.hParams.2, p.hNoGlobals⟩

/-! ### Heap Layout and Constructive Admissibility -/

/-- Base address above Lachesis's generic windows (`sharedGeneric = 2^40`, `paramGeneric = 2^42`,
    `localGeneric = 2^44`, window size `2^24`). -/
def ptxHeapBase : ℕ := 2 ^ 45

def ptxAlignUp (x a : ℕ) : ℕ :=
  if a = 0 then x else ((x + a - 1) / a) * a

private theorem ptxAlignUp_ge (x a : ℕ) : x ≤ ptxAlignUp x a := by
  unfold ptxAlignUp
  split_ifs with h
  · omega
  · have ha : 0 < a := Nat.pos_of_ne_zero h
    have hdiv := Nat.div_add_mod (x + a - 1) a
    have hmod := Nat.mod_lt (x + a - 1) ha
    rw [Nat.mul_comm] at hdiv
    omega

private theorem ptxAlignUp_le (x a : ℕ) (ha : 0 < a) : ptxAlignUp x a ≤ x + a := by
  unfold ptxAlignUp
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp only [hne, ↓reduceIte]
  have := Nat.div_mul_le_self (x + a - 1) a
  omega

private theorem ptxAlignUp_dvd (x a : ℕ) (ha : 0 < a) : ptxAlignUp x a % a = 0 := by
  unfold ptxAlignUp
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp only [hne, ↓reduceIte]
  exact Nat.mul_mod_left _ _

/-- Separated allocations, including empty ones. The intervals `[a, a+la)` and `[b, b+lb)` are disjoint. -/
def DisjointRange (a la b lb : ℕ) : Prop :=
  a + la ≤ b ∨ b + lb ≤ a

/-- Global device heap layout for an ABI v1 PTX launch. -/
structure PtxHeapLayout (numIn numOut : ℕ) where
  paramsAddr       : ℕ
  inViewsDescAddr  : ℕ
  outViewsDescAddr : ℕ
  inAddrs          : Fin numIn → ℕ
  outAddrs         : Fin numOut → ℕ
  scratchAddr      : ℕ
  coinsAddr        : ℕ
  statusAddr       : ℕ

/-- Admissibility of a PTX device heap layout respecting alignment, disjointness, and
    `allowedAliases`. -/
structure AdmissiblePtxLayout {numIn numOut : ℕ}
    (paramCount : ℕ)
    (inSizes : Fin numIn → ℕ)
    (inAligns : Fin numIn → ℕ)
    (outSizes : Fin numOut → ℕ)
    (outAligns : Fin numOut → ℕ)
    (scratchBytes coinBytes : ℕ)
    (allowedAliases : List (Fin numIn × Fin numOut))
    (L : PtxHeapLayout numIn numOut) : Prop where
  params_bounds  : ptxHeapBase ≤ L.paramsAddr ∧ L.paramsAddr + paramCount * 8 < 2 ^ 48 ∧ L.paramsAddr % 8 = 0
  inDesc_bounds  : ptxHeapBase ≤ L.inViewsDescAddr ∧ L.inViewsDescAddr + numIn * 16 < 2 ^ 48 ∧ L.inViewsDescAddr % 8 = 0
  outDesc_bounds : ptxHeapBase ≤ L.outViewsDescAddr ∧ L.outViewsDescAddr + numOut * 16 < 2 ^ 48 ∧ L.outViewsDescAddr % 8 = 0
  in_bounds      : ∀ i, ptxHeapBase ≤ L.inAddrs i ∧ L.inAddrs i + inSizes i < 2 ^ 48 ∧ L.inAddrs i % inAligns i = 0
  out_bounds     : ∀ j, ptxHeapBase ≤ L.outAddrs j ∧ L.outAddrs j + outSizes j < 2 ^ 48 ∧ L.outAddrs j % outAligns j = 0
  scratch_bounds : ptxHeapBase ≤ L.scratchAddr ∧ L.scratchAddr + scratchBytes < 2 ^ 48 ∧ L.scratchAddr % 16 = 0
  coins_bounds   : ((coinBytes = 0 ∧ L.coinsAddr = 0) ∨ ptxHeapBase ≤ L.coinsAddr) ∧
                   L.coinsAddr + coinBytes < 2 ^ 48 ∧ L.coinsAddr % 8 = 0
  status_bounds  : ptxHeapBase ≤ L.statusAddr ∧ L.statusAddr + 4 < 2 ^ 48 ∧ L.statusAddr % 4 = 0
  sys_disjoint :
    let fixed : List (ℕ × ℕ) := [
      (L.paramsAddr, paramCount * 8),
      (L.inViewsDescAddr, numIn * 16),
      (L.outViewsDescAddr, numOut * 16),
      (L.scratchAddr, scratchBytes),
      (L.coinsAddr, coinBytes),
      (L.statusAddr, 4)
    ]
    (∀ a b, a < fixed.length → b < fixed.length → a ≠ b →
      DisjointRange (fixed[a]!).1 (fixed[a]!).2 (fixed[b]!).1 (fixed[b]!).2) ∧
    (∀ i, ∀ r ∈ fixed, DisjointRange (L.inAddrs i) (inSizes i) r.1 r.2) ∧
    (∀ j, ∀ r ∈ fixed, DisjointRange (L.outAddrs j) (outSizes j) r.1 r.2)
  in_disjoint : ∀ i j : Fin numIn, i ≠ j →
    DisjointRange (L.inAddrs i) (inSizes i) (L.inAddrs j) (inSizes j)
  out_disjoint : ∀ j₁ j₂ : Fin numOut, j₁ ≠ j₂ →
    DisjointRange (L.outAddrs j₁) (outSizes j₁) (L.outAddrs j₂) (outSizes j₂)
  in_out_alias : ∀ (i : Fin numIn) (j : Fin numOut),
    DisjointRange (L.inAddrs i) (inSizes i) (L.outAddrs j) (outSizes j) ∨
    ((i, j) ∈ allowedAliases ∧ L.inAddrs i = L.outAddrs j ∧ inSizes i = outSizes j)

private def placeSeqPtx (base : ℕ) : (n : ℕ) → (Fin n → ℕ) → (Fin n → ℕ) → (Fin n → ℕ) × ℕ
  | 0, _, _ => (Fin.elim0, base)
  | n + 1, sz, al =>
    let a0 := ptxAlignUp base (al 0)
    let next := a0 + sz 0
    let (rest, endAddr) := placeSeqPtx next n (fun i => sz i.succ) (fun i => al i.succ)
    (Fin.cases a0 rest, endAddr)

private theorem placeSeqPtx_spec (base : ℕ) :
    ∀ (n : ℕ) (sz al : Fin n → ℕ),
      (∀ i, 0 < al i) →
      let res := placeSeqPtx base n sz al
      base ≤ res.2 ∧
      res.2 ≤ base + ∑ i : Fin n, (sz i + al i) ∧
      (∀ i, base ≤ res.1 i ∧ res.1 i + sz i ≤ res.2 ∧ res.1 i % al i = 0) ∧
      (∀ i j, i ≠ j → DisjointRange (res.1 i) (sz i) (res.1 j) (sz j))
  | 0, _, _, _ => by
    refine ⟨le_rfl, by simp [placeSeqPtx], fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, sz, al, hal => by
    have ih := placeSeqPtx_spec (ptxAlignUp base (al 0) + sz 0) n
      (fun i => sz i.succ) (fun i => al i.succ) (fun i => hal i.succ)
    rcases ih with ⟨hge, hle, hbounds, hdisj⟩
    have ha0_ge : base ≤ ptxAlignUp base (al 0) := ptxAlignUp_ge base (al 0)
    have ha0_le : ptxAlignUp base (al 0) ≤ base + al 0 := ptxAlignUp_le base (al 0) (hal 0)
    have ha0_mod : ptxAlignUp base (al 0) % al 0 = 0 := ptxAlignUp_dvd base (al 0) (hal 0)
    simp only [placeSeqPtx]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      omega
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.cases_zero]
        exact ⟨ha0_ge, by omega, ha0_mod⟩
      · intro k
        simp only [Fin.cases_succ]
        have hk := hbounds k
        exact ⟨by omega, hk.2.1, hk.2.2⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ k =>
          simp only [Fin.cases_zero, Fin.cases_succ]
          have hk := hbounds k
          exact Or.inl (by omega)
      | succ k =>
        induction j using Fin.cases with
        | zero =>
          simp only [Fin.cases_zero, Fin.cases_succ]
          have hk := hbounds k
          exact Or.inr (by omega)
        | succ m =>
          simp only [Fin.cases_succ]
          have hkm : k ≠ m := fun h => hij (by rw [h])
          exact hdisj k m hkm

private theorem chain_disjoint (rs : List (ℕ × ℕ))
    (hChain : ∀ i (hi : i + 1 < rs.length), (rs[i]'(by omega)).1 + (rs[i]'(by omega)).2 ≤ (rs[i + 1]'hi).1)
    (a b : ℕ) (ha : a < rs.length) (hb : b < rs.length) (hne : a ≠ b) :
    DisjointRange (rs[a]!).1 (rs[a]!).2 (rs[b]!).1 (rs[b]!).2 := by
  have hMono : ∀ i j (hi : i < rs.length) (hj : j < rs.length), i < j →
      (rs[i]'hi).1 + (rs[i]'hi).2 ≤ (rs[j]'hj).1 := by
    intro i j hi hj hij
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hEq : i = j
      · subst hEq
        exact hChain i hj
      · have hlt : i < j := by omega
        have h1 := ih (by omega) hlt
        have h2 := hChain j hj
        omega
  simp only [getElem!_pos rs a ha, getElem!_pos rs b hb]
  by_cases hlt : a < b
  · exact Or.inl (hMono a b ha hb hlt)
  · exact Or.inr (hMono b a hb ha (by omega))

/-- Constructive non-vacuity lemma: every `AbiLayout` satisfying `aligns_valid` and
    `footprint_fits` admits at least one concrete `PtxHeapLayout` satisfying
    `AdmissiblePtxLayout`. -/
theorem exists_admissible_layout {In Out : Type} (abi : AbiLayout In Out) :
    ∃ L : PtxHeapLayout abi.numInputs abi.numOutputs,
      AdmissiblePtxLayout abi.paramCount abi.inSizes abi.inAligns
        abi.outSizes abi.outAligns abi.scratchBytes abi.coinBytes abi.allowedAliases L := by
  set b0 := ptxHeapBase
  set b1 := ptxAlignUp (b0 + abi.paramCount * 8) 8
  set b2 := ptxAlignUp (b1 + abi.numInputs * 16) 8
  set b3 := ptxAlignUp (b2 + abi.numOutputs * 16) 16
  set b4 := ptxAlignUp (b3 + abi.scratchBytes) 8
  set b5 := ptxAlignUp (b4 + abi.coinBytes) 4
  set b6 := b5 + 4
  set inPlaced := placeSeqPtx b6 abi.numInputs abi.inSizes abi.inAligns
  set b7 := inPlaced.2
  set outPlaced := placeSeqPtx b7 abi.numOutputs abi.outSizes abi.outAligns
  set b8 := outPlaced.2
  have hInPos : ∀ i, 0 < abi.inAligns i := fun i => by have := (abi.aligns_valid.1 i).1; omega
  have hOutPos : ∀ j, 0 < abi.outAligns j := fun j => by have := (abi.aligns_valid.2 j).1; omega
  have hInSpec := placeSeqPtx_spec b6 abi.numInputs abi.inSizes abi.inAligns hInPos
  have hOutSpec := placeSeqPtx_spec b7 abi.numOutputs abi.outSizes abi.outAligns hOutPos
  change b6 ≤ b7 ∧ b7 ≤ b6 + ∑ i, (abi.inSizes i + abi.inAligns i) ∧
    (∀ i, b6 ≤ inPlaced.1 i ∧ inPlaced.1 i + abi.inSizes i ≤ b7 ∧ inPlaced.1 i % abi.inAligns i = 0) ∧
    (∀ i j, i ≠ j → DisjointRange (inPlaced.1 i) (abi.inSizes i) (inPlaced.1 j) (abi.inSizes j)) at hInSpec
  change b7 ≤ b8 ∧ b8 ≤ b7 + ∑ j, (abi.outSizes j + abi.outAligns j) ∧
    (∀ j, b7 ≤ outPlaced.1 j ∧ outPlaced.1 j + abi.outSizes j ≤ b8 ∧ outPlaced.1 j % abi.outAligns j = 0) ∧
    (∀ i j, i ≠ j → DisjointRange (outPlaced.1 i) (abi.outSizes i) (outPlaced.1 j) (abi.outSizes j)) at hOutSpec
  have h1_ge : b0 + abi.paramCount * 8 ≤ b1 := ptxAlignUp_ge _ 8
  have h1_le : b1 ≤ b0 + abi.paramCount * 8 + 8 := ptxAlignUp_le _ 8 (by decide)
  have h2_ge : b1 + abi.numInputs * 16 ≤ b2 := ptxAlignUp_ge _ 8
  have h2_le : b2 ≤ b1 + abi.numInputs * 16 + 8 := ptxAlignUp_le _ 8 (by decide)
  have h3_ge : b2 + abi.numOutputs * 16 ≤ b3 := ptxAlignUp_ge _ 16
  have h3_le : b3 ≤ b2 + abi.numOutputs * 16 + 16 := ptxAlignUp_le _ 16 (by decide)
  have h4_ge : b3 + abi.scratchBytes ≤ b4 := ptxAlignUp_ge _ 8
  have h4_le : b4 ≤ b3 + abi.scratchBytes + 8 := ptxAlignUp_le _ 8 (by decide)
  have h5_ge : b4 + abi.coinBytes ≤ b5 := ptxAlignUp_ge _ 4
  have h5_le : b5 ≤ b4 + abi.coinBytes + 4 := ptxAlignUp_le _ 4 (by decide)
  have hB0Val : b0 = 2 ^ 45 := rfl
  have hB0Mod8 : b0 % 8 = 0 := by
    rw [hB0Val]
    have : (2 : ℕ) ^ 45 = 8 * 2 ^ 42 := by norm_num
    rw [this]
    exact Nat.mul_mod_right 8 (2 ^ 42)
  have hTotalMax : b8 < 2 ^ 48 := by
    have hfp := abi.footprint_fits
    have hInEnd : b7 ≤ b6 + ∑ i, (abi.inSizes i + abi.inAligns i) := hInSpec.2.1
    have hOutEnd : b8 ≤ b7 + ∑ j, (abi.outSizes j + abi.outAligns j) := hOutSpec.2.1
    have hMul : (abi.numInputs + abi.numOutputs) * 16 = abi.numInputs * 16 + abi.numOutputs * 16 :=
      Nat.add_mul _ _ _
    omega
  refine ⟨{
    paramsAddr := b0, inViewsDescAddr := b1, outViewsDescAddr := b2,
    inAddrs := inPlaced.1, outAddrs := outPlaced.1,
    scratchAddr := b3, coinsAddr := b4, statusAddr := b5
  }, ?_⟩
  refine {
    params_bounds := ⟨le_rfl, by dsimp; omega, hB0Mod8⟩
    inDesc_bounds := ⟨by dsimp; omega, by dsimp; omega, ptxAlignUp_dvd _ 8 (by decide)⟩
    outDesc_bounds := ⟨by dsimp; omega, by dsimp; omega, ptxAlignUp_dvd _ 8 (by decide)⟩
    in_bounds := fun i => by
      have hi := hInSpec.2.2.1 i
      exact ⟨by dsimp; omega, by dsimp; omega, hi.2.2⟩
    out_bounds := fun j => by
      have hj := hOutSpec.2.2.1 j
      exact ⟨by dsimp; omega, by dsimp; omega, hj.2.2⟩
    scratch_bounds := ⟨by dsimp; omega, by dsimp; omega, ptxAlignUp_dvd _ 16 (by decide)⟩
    coins_bounds := ⟨Or.inr (by dsimp; omega), by dsimp; omega, ptxAlignUp_dvd _ 8 (by decide)⟩
    status_bounds := ⟨by dsimp; omega, by dsimp; omega, ptxAlignUp_dvd _ 4 (by decide)⟩
    sys_disjoint := by
      refine ⟨?_, ?_, ?_⟩
      · intro a b ha hb hne
        refine chain_disjoint _ ?_ a b ha hb hne
        intro k hk
        match k with
        | 0 => exact h1_ge
        | 1 => exact h2_ge
        | 2 => exact h3_ge
        | 3 => exact h4_ge
        | 4 => exact h5_ge
        | k + 5 => exfalso; simp at hk; omega
      · intro i r hr
        have hi := hInSpec.2.2.1 i
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact Or.inr (by dsimp; omega)
      · intro j r hr
        have hj := hOutSpec.2.2.1 j
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact Or.inr (by dsimp; omega)
    in_disjoint := hInSpec.2.2.2
    out_disjoint := hOutSpec.2.2.2
    in_out_alias := fun i j => by
      have hi := hInSpec.2.2.1 i
      have hj := hOutSpec.2.2.1 j
      exact Or.inl (Or.inl (by dsimp; omega))
  }

/-! ### Constructing the Lachesis `KLaunch` from ABI v1 Heap Layout -/

private def byteOfU64LE (v : UInt64) (off : ℕ) : Fin 256 :=
  let b := (v.toNat >>> (8 * off)) % 256
  ⟨b, Nat.mod_lt _ (by decide)⟩

private def byteOfNatLE (v : ℕ) (off : ℕ) : Fin 256 :=
  ⟨(v >>> (8 * off)) % 256, Nat.mod_lt _ (by decide)⟩

private def byteArrayInit (b : ByteArray) (off : ℕ) : Option (Fin 256) :=
  if h : off < b.data.size then
    some ⟨(b.data[off]'h).toNat, (b.data[off]'h).toNat_lt⟩
  else none

/-- Canonical allocation indices in `abiLaunch`:
    - `0`: `params` (R)
    - `1`: `inViewsDesc` (R)
    - `2`: `outViewsDesc` (R)
    - `3`: `scratch` (RW)
    - `4`: `coins` (R)
    - `5`: `status` (RW, initialized to 0)
    - `6 .. 6 + numOut - 1`: `outBufs` (RW; initialized from aliased `inView` if aliased, else arbitrary)
    - `6 + numOut ..`: non-aliased `inBufs` (R). -/
def isWritableAllocIdx (numOut k : ℕ) : Bool :=
  k == 3 || k == 5 || (6 ≤ k && k < 6 + numOut)

/-- Construct the Lachesis `KLaunch` for a given `PtxLaunchConfig`, heap layout, and initial
    scratch/output bytes. -/
def abiLaunch {numIn numOut : ℕ}
    (cfg : PtxLaunchConfig)
    (params : List UInt64)
    (inViews : Fin numIn → ByteArray)
    (coins : ByteArray)
    (outSizes : Fin numOut → ℕ)
    (scratchBytes : ℕ)
    (L : PtxHeapLayout numIn numOut)
    (initScratch : ℕ → Option (Fin 256))
    (initOut : Fin numOut → ℕ → Option (Fin 256)) : KLaunch :=
  let paramsAlloc : Alloc := {
    base := L.paramsAddr
    size := params.length * 8
    init := fun off =>
      match params[off / 8]? with
      | some w => some (byteOfU64LE w (off % 8))
      | none => none
  }
  let inDescAlloc : Alloc := {
    base := L.inViewsDescAddr
    size := numIn * 16
    init := fun off =>
      let idx := off / 16
      let rem := off % 16
      if h : idx < numIn then
        let i : Fin numIn := ⟨idx, h⟩
        if rem < 8 then some (byteOfNatLE (L.inAddrs i) rem)
        else some (byteOfNatLE (inViews i).size (rem - 8))
      else none
  }
  let outDescAlloc : Alloc := {
    base := L.outViewsDescAddr
    size := numOut * 16
    init := fun off =>
      let idx := off / 16
      let rem := off % 16
      if h : idx < numOut then
        let j : Fin numOut := ⟨idx, h⟩
        if rem < 8 then some (byteOfNatLE (L.outAddrs j) rem)
        else some (byteOfNatLE (outSizes j) (rem - 8))
      else none
  }
  let scratchAlloc : Alloc := {
    base := L.scratchAddr
    size := scratchBytes
    init := initScratch
  }
  let coinsAlloc : Alloc := {
    base := L.coinsAddr
    size := coins.size
    init := byteArrayInit coins
  }
  let statusAlloc : Alloc := {
    base := L.statusAddr
    size := 4
    init := fun off => if off < 4 then some 0 else none
  }
  -- Output allocations (indices `6 .. 6 + numOut - 1`); if an input aliases output `j`,
  -- initialize its bytes from that input.
  let outAllocs : List Alloc := List.ofFn fun j : Fin numOut =>
    let aliasedIn := (List.finRange numIn).find? fun i =>
      L.inAddrs i == L.outAddrs j && (inViews i).size == outSizes j && outSizes j > 0
    {
      base := L.outAddrs j
      size := outSizes j
      init := match aliasedIn with
        | some i => byteArrayInit (inViews i)
        | none => initOut j
    }
  -- Non-aliased input allocations (indices `6 + numOut ..`)
  let nonAliasedInAllocs : List Alloc :=
    (List.finRange numIn).filterMap fun i =>
      let isAliased := (List.finRange numOut).any fun j =>
        L.inAddrs i == L.outAddrs j && (inViews i).size == outSizes j && outSizes j > 0
      if isAliased then none
      else some {
        base := L.inAddrs i
        size := (inViews i).size
        init := byteArrayInit (inViews i)
      }
  {
    grid := (cfg.gridX.toNat, cfg.gridY.toNat, cfg.gridZ.toNat)
    block := (cfg.blockX.toNat, cfg.blockY.toNat, cfg.blockZ.toNat)
    dyn := cfg.sharedBytes.toNat
    args := [L.paramsAddr, L.inViewsDescAddr, L.outViewsDescAddr,
             L.scratchAddr, L.coinsAddr, L.statusAddr]
    allocs := [paramsAlloc, inDescAlloc, outDescAlloc, scratchAlloc, coinsAlloc, statusAlloc] ++
              outAllocs ++ nonAliasedInAllocs
  }

/-! ### Synchronized Coherence-Last Readback and Framing -/

/-- Coherence-last byte value at heap location `Loc.heap k off` in a Lachesis execution `G`,
    extracting the exact byte corresponding to `(Loc.heap k off)` within the write's footprint
    via `Val.part` (correctly handling multi-byte stores). -/
def LastHeapByte {Th Cta Clu E : Type} [Inhabited Cta] (G : Exec (ids Th Cta Clu Loc) E) (k off : ℕ) (b : UInt8) : Prop :=
  ∃ w j, G.Writes w ∧ (G.fp w)[j]? = some (Loc.heap k off) ∧
    (∀ w', G.Writes w' → G.In w' (Loc.heap k off) → ¬ G.co w w') ∧
    (G.wv w).part 8 j = some b.toNat

/-- Framing: no non-init write in `G` modifies any read-only heap allocation
    (`params`, `inViewsDesc`, `outViewsDesc`, `coins`, or non-aliased `inViews`)
    or any module-level `.global` variable (`Loc.byte`). -/
def PreservesReadOnly {Th Cta Clu E : Type} [Inhabited Cta] (numOut : ℕ) (G : Exec (ids Th Cta Clu Loc) E) : Prop :=
  ∀ w l, G.Writes w → ¬ G.IsInit w → G.In w l →
    match l with
    | .heap k _ => isWritableAllocIdx numOut k = true
    | .byte _ none _ => False
    | _ => True

/-- Synchronized readback of the 4-byte little-endian `status` word (allocation index `5`)
    and every `outViews j` (allocation index `6 + j.val`). -/
def ReadsOutput {Th Cta Clu E : Type} [Inhabited Cta] {numOut : ℕ}
    (G : Exec (ids Th Cta Clu Loc) E) (outSizes : Fin numOut → ℕ)
    (status : UInt32) (outViews : Fin numOut → ByteArray) : Prop :=
  (∀ k : Fin 4, LastHeapByte G 5 k.val ((status >>> UInt32.ofNat (8 * k.val)) &&& 0xFF).toUInt8) ∧
  (∀ j : Fin numOut, ∃ hsz : (outViews j).size = outSizes j,
    ∀ off (hoff : off < outSizes j),
      LastHeapByte G (6 + j.val) off
        ((outViews j).data[off]'(by change (outViews j).data.size = outSizes j at hsz; omega)))

/-- Trusted relational PTX semantics (`ptxSemantics`, `launch = some cfg`), backed by Lachesis:
    1. Launch geometry must be `some cfg` with non-empty grid and block.
    2. For every admissible aligned device heap layout `L` and arbitrary initial scratch/output
       memory, the constructed Lachesis launch `ℓ` is admitted (`ℓ.Admits prog.decoded`) and safe
       (`(ℓ.prog prog.decoded).Safe`, which enforces RW/WW race freedom, UB freedom, and hang freedom).
    3. At least one complete admitted Lachesis execution exists.
    4. Every complete admitted Lachesis execution preserves all read-only allocations (framing) and
       produces the exact synchronized coherence-last `(status, outViews)`. -/
def ptxSemantics : RelationalSemantics PtxProgram where
  decode := decodePtx
  Terminates := fun prog launch params numIn numOut inViews inAligns coins
                    outSizes outAligns scratchBytes allowedAliases status outViews =>
    ∃ cfg : PtxLaunchConfig,
      launch = some cfg ∧
      cfg.gridX.toNat > 0 ∧ cfg.gridY.toNat > 0 ∧ cfg.gridZ.toNat > 0 ∧
      cfg.blockX.toNat > 0 ∧ cfg.blockY.toNat > 0 ∧ cfg.blockZ.toNat > 0 ∧
      ∀ (L : PtxHeapLayout numIn numOut),
        AdmissiblePtxLayout params.length (fun i => (inViews i).size) inAligns
          outSizes outAligns scratchBytes coins.size allowedAliases L →
        ∀ (initScratch : ℕ → Option (Fin 256)) (initOut : Fin numOut → ℕ → Option (Fin 256)),
          let ℓ := abiLaunch cfg params inViews coins outSizes scratchBytes L initScratch initOut
          let P := ℓ.prog prog.decoded
          ℓ.Admits prog.decoded ∧
          P.Safe ∧
          (∃ runs, P.Complete runs ∧ P.Runs runs ∧
            ∃ (E : Type) (G : Exec _ E), P.Executes runs G ∧ G.Admitted) ∧
          (∀ runs, P.Complete runs → P.Runs runs →
            ∀ (E : Type) (G : Exec _ E), P.Executes runs G → G.Admitted →
              PreservesReadOnly numOut G ∧ ReadsOutput G outSizes status outViews)

/-! ### Coin-Permutation and Disjoint-Lane Composition Lemmas -/

/-- If a randomized PTX kernel's per-coin function `f` agrees with a sequential TM function `g`
    up to any byte permutation `σ` of the `n`-byte coin buffer (e.g., parallel GPU lane slicing),
    their output pushforward distributions under `uniformCoinBytes n` are identical. -/
theorem ptx_coin_perm_pmf_eq {α : Type} {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (f g : ByteArray → α)
    (hfg : ∀ r : ByteArray, (h : r.size = n) →
      f r = g (bytesOfFn (fun i =>
        let byte := r.data[(σ i).val]'(h ▸ (σ i).isLt)
        ⟨byte.toNat, byte.toNat_lt⟩))) :
    (uniformCoinBytes n).map f = (uniformCoinBytes n).map g := by
  let permBytes : ByteArray → ByteArray := fun b =>
    if h : b.size = n then
      bytesOfFn (fun i =>
        let byte := b.data[(σ i).val]'(h ▸ (σ i).isLt)
        ⟨byte.toNat, byte.toNat_lt⟩)
    else b
  have hlaw : (uniformCoinBytes n).map permBytes = uniformCoinBytes n :=
    uniformCoinBytes_map_perm σ
  conv_rhs => rw [← hlaw, PMF.map_comp]
  ext y
  simp only [PMF.map_apply, Function.comp]
  apply tsum_congr
  intro r
  by_cases hr : r.size = n
  · have hEq : f r = g (permBytes r) := by
      simpa [permBytes, dite_eq_left hr] using hfg r hr
    rw [hEq]
  · simp [uniformCoinBytes_apply, hr]

/-- If two byte-slices are disjoint, writing to one preserves every byte of the other. -/
theorem disjoint_lanes_noninterference {a la b lb x : ℕ}
    (hdisj : DisjointRange a la b lb) (hInA : a ≤ x ∧ x < a + la) :
    ¬ (b ≤ x ∧ x < b + lb) := by
  rcases hdisj with hab | hba <;> omega

end SigabaNeo.Hardware.PTX
