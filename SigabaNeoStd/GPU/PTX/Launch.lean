import SigabaNeoStd.GPU.PTX.Sym
import SigabaNeoStd.GPU.PTX.Words

/-!
# Generic `Terminates` Theorem for Word-Vector PTX Kernels (`PtxSym.Launch`)

`terminates_of_reach` turns a symbolic run (`PtxSym.Reach`) of a single-thread ABI v1 kernel with
`numIn` input vectors of possibly different lengths, one output vector of `N` words and no coins into
`ptxSemantics.Terminates`. The run only sees the memory facts in `Ctx`. Standard axioms only.
-/

namespace PtxSym

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-- Rewrite lemma avoiding unfolding large PTX artifact payloads during `ptxSemantics.decode`. -/
theorem ptxSemantics_decode_eq (a : Artifact) : ptxSemantics.decode a = decodePtx a := rfl

/-- Helper: extract parameter initial byte values when `d.params.map (·.name)` is a 6-element list of distinct names. -/
theorem prog_init_params_six {d : KDecoded} {ℓ : KLaunch}
    {n0 n1 n2 n3 n4 n5 : String} {a0 a1 a2 a3 a4 a5 : ℕ}
    (hNames : d.params.map (·.name) = [n0, n1, n2, n3, n4, n5])
    (hArgs : ℓ.args = [a0, a1, a2, a3, a4, a5])
    (h01 : n0 ≠ n1) (h02 : n0 ≠ n2) (h12 : n1 ≠ n2)
    (h05 : n0 ≠ n5) (h15 : n1 ≠ n5) (h25 : n2 ≠ n5)
    (h35 : n3 ≠ n5) (h45 : n4 ≠ n5)
    (h04 : n0 ≠ n4) (h14 : n1 ≠ n4) (h24 : n2 ≠ n4) (h34 : n3 ≠ n4) :
    (∀ j, (ℓ.prog d).init (.byte n0 none j) = .num (bits a0 (8 * j) 8)) ∧
    (∀ j, (ℓ.prog d).init (.byte n1 none j) = .num (bits a1 (8 * j) 8)) ∧
    (∀ j, (ℓ.prog d).init (.byte n2 none j) = .num (bits a2 (8 * j) 8)) ∧
    (∀ j, (ℓ.prog d).init (.byte n4 none j) = .num (bits a4 (8 * j) 8)) ∧
    (∀ j, (ℓ.prog d).init (.byte n5 none j) = .num (bits a5 (8 * j) 8)) := by
  match hps : d.params, hNames with
  | [p0, p1, p2, p3, p4, p5], h =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
    obtain ⟨hn0, hn1, hn2, hn3, hn4, hn5⟩ := h
    have hFind0 : (d.params.zip ℓ.args).find? (·.1.name == n0) = some (p0, a0) := by
      rw [hps, hArgs]; simp [hn0]
    have hFind1 : (d.params.zip ℓ.args).find? (·.1.name == n1) = some (p1, a1) := by
      rw [hps, hArgs]; simp [hn0, hn1, h01]
    have hFind2 : (d.params.zip ℓ.args).find? (·.1.name == n2) = some (p2, a2) := by
      rw [hps, hArgs]; simp [hn0, hn1, hn2, h02, h12]
    have hFind4 : (d.params.zip ℓ.args).find? (·.1.name == n4) = some (p4, a4) := by
      rw [hps, hArgs]; simp [hn0, hn1, hn2, hn3, hn4, h04, h14, h24, h34]
    have hFind5 : (d.params.zip ℓ.args).find? (·.1.name == n5) = some (p5, a5) := by
      rw [hps, hArgs]; simp [hn0, hn1, hn2, hn3, hn4, hn5, h05, h15, h25, h35, h45]
    exact ⟨fun j => prog_init_param_byte' hFind0 j,
           fun j => prog_init_param_byte' hFind1 j,
           fun j => prog_init_param_byte' hFind2 j,
           fun j => prog_init_param_byte' hFind4 j,
           fun j => prog_init_param_byte' hFind5 j⟩

/-- Initial bytes of the scratch parameter. -/
theorem prog_init_param3 {d : KDecoded} {ℓ : KLaunch}
    {n0 n1 n2 n3 n4 n5 : String} {a0 a1 a2 a3 a4 a5 : ℕ}
    (hNames : d.params.map (·.name) = [n0, n1, n2, n3, n4, n5]) (hArgs : ℓ.args = [a0, a1, a2, a3, a4, a5])
    (h03 : n0 ≠ n3) (h13 : n1 ≠ n3) (h23 : n2 ≠ n3) (j : ℕ) :
    (ℓ.prog d).init (.byte n3 none j) = .num (bits a3 (8 * j) 8) := by
  match hps : d.params, hNames with
  | [p0, p1, p2, p3, p4, p5], h =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
    obtain ⟨hn0, hn1, hn2, hn3, _, _⟩ := h
    have hFind : (d.params.zip ℓ.args).find? (·.1.name == n3) = some (p3, a3) := by
      rw [hps, hArgs]; simp [hn0, hn1, hn2, hn3, h03, h13, h23]
    exact prog_init_param_byte' hFind j

/-- Chain two read-only/pure `PtxSeg` segments while keeping `written := fun _ => False`. -/
def PtxSeg.thenNoWr {T : Type} [Subsingleton T] [Inhabited T]
    {P : Prog T Nat Nat Loc Reg} {numOut : ℕ} {writeLocs : Loc → Prop}
    {s0 s1 s2 : TState Reg}
    (a : PtxSeg P numOut writeLocs s0 s1 (fun _ => False))
    (b : PtxSeg P numOut writeLocs s1 s2 (fun _ => False)) :
    PtxSeg P numOut writeLocs s0 s2 (fun _ => False) :=
  (a.trans b (fun _ h => h.elim)).weakenWritten (fun _ h => h.elim id id)

/-- Decoded-kernel facts, all closed by computation for a concrete kernel. -/
structure KernelOk (d : KDecoded) (C : List PInstr) (n0 n1 n2 n3 n4 n5 : String) : Prop where
  ext : d.ext = none
  dirs : d.dirs = []
  peers : d.peers = false
  params : d.params.length = 6 ∧ ∀ v ∈ d.params, v.size = 8
  simple : bodyIsSimple d.body = true
  onlyP : ∀ v ∈ d.V.vars, v.space = .param
  names : d.params.map (·.name) = [n0, n1, n2, n3, n4, n5]
  distinct : [n0, n1, n2, n3, n4, n5].Nodup
  loc0 : d.V.locate 0 0 .param 8 262144 = some (.byte n0 none 0)
  loc0B : (List.range 8).mapM (fun j => d.V.locate 0 0 .param 1 (262144 + j)) =
    some ((List.range 8).map fun j => .byte n0 none j)
  loc1 : d.V.locate 0 0 .param 8 524288 = some (.byte n1 none 0)
  loc1B : (List.range 8).mapM (fun j => d.V.locate 0 0 .param 1 (524288 + j)) =
    some ((List.range 8).map fun j => .byte n1 none j)
  loc2 : d.V.locate 0 0 .param 8 786432 = some (.byte n2 none 0)
  loc2B : (List.range 8).mapM (fun j => d.V.locate 0 0 .param 1 (786432 + j)) =
    some ((List.range 8).map fun j => .byte n2 none j)
  loc4 : d.V.locate 0 0 .param 8 1310720 = some (.byte n4 none 0)
  loc4B : (List.range 8).mapM (fun j => d.V.locate 0 0 .param 1 (1310720 + j)) =
    some ((List.range 8).map fun j => .byte n4 none j)
  loc5 : d.V.locate 0 0 .param 8 1572864 = some (.byte n5 none 0)
  loc5B : (List.range 8).mapM (fun j => d.V.locate 0 0 .param 1 (1572864 + j)) =
    some ((List.range 8).map fun j => .byte n5 none j)
  body : d.body = C

/-- Word `k` of a byte array (`0` out of range). -/
def wordAt (ba : ByteArray) (k : ℕ) : UInt64 := (readU64LE ba (8 * k)).getD 0

/-- What a kernel run may use: its code, its parameters and its memory. -/
structure Ctx {T : Type} [Inhabited T] (P : Prog T Nat Nat Loc Reg) (WL : Loc → Prop)
    (C : List PInstr) (N : ℕ) (params : List UInt64) {numIn : ℕ} (M : Fin numIn → ℕ)
    (inViews : Fin numIn → ByteArray) (pA iD oD : UInt64) (inA : Fin numIn → UInt64) (outA : UInt64) : Prop where
  code : (P.env default).code = C
  p0 : RdP P WL (UInt64.ofNat 262144) pA
  p1 : RdP P WL (UInt64.ofNat 524288) iD
  p2 : RdP P WL (UInt64.ofNat 786432) oD
  prm : ∀ i (hi : i < params.length), RdG P WL (off pA (8 * i)) params[i]
  prm32 : ∀ i (hi : i < params.length), Rd32 P WL (off pA (8 * i)) (low32 params[i])
  inD : ∀ i : Fin numIn, RdG P WL (off iD (16 * i.val)) (inA i)
  outD : RdG P WL oD outA
  rd : ∀ (i : Fin numIn), ∀ k < M i, RdG P WL (inA i + UInt64.ofNat (8 * k)) (wordAt (inViews i) k)
  wr : ∀ k < N, WrG P WL (outA + UInt64.ofNat (8 * k)) k

/-- `Ctx` plus the coin buffer and the status word. -/
structure CoinCtx {T : Type} [Inhabited T] (P : Prog T Nat Nat Loc Reg) (WL : Loc → Prop)
    (C : List PInstr) (N : ℕ) (params : List UInt64) {numIn : ℕ} (M : Fin numIn → ℕ)
    (inViews : Fin numIn → ByteArray) (coins : ByteArray) (pA iD oD : UInt64) (inA : Fin numIn → UInt64) (outA cA sA : UInt64) : Prop
    extends Ctx P WL C N params M inViews pA iD oD inA outA where
  p4 : RdP P WL (UInt64.ofNat 1310720) cA
  p5 : RdP P WL (UInt64.ofNat 1572864) sA
  coinB : ∀ i < coins.size, RdB P WL (cA + UInt64.ofNat i) (UInt64.ofNat (coins.data.getD i 0).toNat)
  coinW : ∀ k, 8 * k + 8 ≤ coins.size → RdG P WL (cA + UInt64.ofNat (8 * k)) (wordAt coins k)

/-- How a run ends: `exit` with status `0`, or a store of status `1` followed by `exit`. -/
def Ends (C : List PInstr) (sA : UInt64) (status : UInt32) (e : ℕ) (ρ : SymRegs) : Prop :=
  (status = 0 ∧ C[e]? = some (none, .exit)) ∨
  (status = 1 ∧ ∃ a b, C[e]? = some (none, .st .weak (.sp .global) 4 a [b]) ∧
    symSrc ρ a = some sA ∧ symSrc ρ b = some 1 ∧ C[e + 1]? = some (none, .exit))

private theorem stHeap32_hasWrite {T : Type} [Subsingleton T] [Inhabited T]
    {P : Prog T Nat Nat Loc Reg} {numOut : ℕ} {writeLocs : Loc → Prop}
    {s : TState Reg} {addrSrc valSrc : Src Reg} {addr : ℕ}
    (status : UInt32) (hs : status = 0 ∨ status = 1)
    (hFault : s.fault = false)
    (hCode : (P.env default).code[s.pc]? = some (none, .st .weak (.sp .global) 4 addrSrc [valSrc]))
    (hAddr : s.val (P.env default) addrSrc = some addr)
    (hVal : s.val (P.env default) valSrc = some status.toNat)
    (hElems : (P.env default).elems (.sp .global) 4 1 addr =
      some [(List.range 4).map fun j => .heap 5 j])
    (hWr : isWritableAllocIdx numOut 5 = true)
    (hInWr : ∀ j < 4, writeLocs (.heap 5 j))
    (k : Fin 4) :
    HasWrite (PtxSeg.stHeap32 (P := P) (numOut := numOut) (writeLocs := writeLocs)
      hFault hCode hAddr hVal hElems hWr hInWr).tr 5 k.val
      ((status >>> UInt32.ofNat (8 * k.val) &&& 0xFF).toUInt8) := by
  refine ⟨0, (List.range 4).map fun j => .heap 5 (0 + j), status.toNat % 2 ^ 32, k.val, rfl, ?_, ?_⟩
  · simp [k.isLt]
  · have hk4 := k.isLt
    rcases hs with rfl | rfl <;> interval_cases k.val <;> decide

theorem low32_ofNat {s : ℕ} (hs : s < 2 ^ 32) : low32 (UInt64.ofNat s) = UInt64.ofNat s := by
  unfold low32
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega), Nat.mod_eq_of_lt hs]

private theorem add_ofNat_toNat {a b : ℕ} (h : a + b < 2 ^ 64) :
    (UInt64.ofNat a + UInt64.ofNat b).toNat = a + b := by
  rw [← UInt64.ofNat_add, toNat_ofNat_lt h]

/-- The launch of a one-thread kernel with one output of `N` words. -/
abbrev byteLaunch {numIn : ℕ} (params : List UInt64) (inViews : Fin numIn → ByteArray) (coins : ByteArray) (N Sc : ℕ)
    (L : PtxHeapLayout numIn 1) (initScratch : ℕ → Option (Fin 256)) (initOut : Fin 1 → ℕ → Option (Fin 256)) : KLaunch :=
  abiLaunch singleThreadPtxConfig params inViews coins (fun _ => N) Sc L initScratch initOut

instance byteLaunchInhabited {numIn : ℕ} (params : List UInt64) (inViews : Fin numIn → ByteArray) (coins : ByteArray)
    (N Sc : ℕ) (L : PtxHeapLayout numIn 1) (initScratch : ℕ → Option (Fin 256)) (initOut : Fin 1 → ℕ → Option (Fin 256)) :
    Inhabited (Fin (byteLaunch params inViews coins N Sc L initScratch initOut).nctas ×
      Fin (byteLaunch params inViews coins N Sc L initScratch initOut).nthreads) :=
  ⟨(⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩)⟩

instance byteLaunchSubsingleton {numIn : ℕ} (params : List UInt64) (inViews : Fin numIn → ByteArray) (coins : ByteArray)
    (N Sc : ℕ) (L : PtxHeapLayout numIn 1) (initScratch : ℕ → Option (Fin 256)) (initOut : Fin 1 → ℕ → Option (Fin 256)) :
    Subsingleton (Fin (byteLaunch params inViews coins N Sc L initScratch initOut).nctas ×
      Fin (byteLaunch params inViews coins N Sc L initScratch initOut).nthreads) :=
  ⟨fun ⟨⟨a1, h1⟩, ⟨a2, h2⟩⟩ ⟨⟨b1, h3⟩, ⟨b2, h4⟩⟩ => by
    change a1 < 1 at h1; change a2 < 1 at h2; change b1 < 1 at h3; change b2 < 1 at h4
    congr <;> omega⟩

abbrev launch1 {numIn : ℕ} (params : List UInt64) (inViews : Fin numIn → ByteArray) (coins : ByteArray) (N Sc : ℕ)
    (L : PtxHeapLayout numIn 1) (initScratch : ℕ → Option (Fin 256)) (initOut : Fin 1 → ℕ → Option (Fin 256)) : KLaunch :=
  byteLaunch params inViews coins (8 * N) Sc L initScratch initOut

/-- Decoded facts about the scratch parameter. -/
structure ScratchParam (d : KDecoded) (n3 : String) : Prop where
  loc3 : d.V.locate 0 0 .param 8 1048576 = some (.byte n3 none 0)
  loc3B : (List.range 8).mapM (fun j => d.V.locate 0 0 .param 1 (1048576 + j)) =
    some ((List.range 8).map fun j => .byte n3 none j)

/-- Memory facts of a launch. `WL` holds of the output bytes, and at most of scratch, output and status bytes. -/
structure LaunchFacts {T : Type} [Inhabited T] (P : Prog T Nat Nat Loc Reg) (WL : Loc → Prop)
    (d : KDecoded) (n3 : String) (Sc : ℕ) (scA stA : ℕ) : Prop where
  stA_lt : stA < 2 ^ 48
  status : (P.env default).elems (.sp .global) 4 1 stA = some [(List.range 4).map fun j => .heap 5 j]
  statusInit : ∀ j < 4, P.init (.heap 5 j) = .num 0
  scratch : ∀ k, 8 * k + 8 ≤ Sc → (P.env default).elems (.sp .global) 8 1 (UInt64.ofNat scA + UInt64.ofNat (8 * k)).toNat =
    some [(List.range 8).map fun j => .heap 3 (8 * k + j)]
  p3 : ScratchParam d n3 → RdP P WL (UInt64.ofNat 1048576) (UInt64.ofNat scA)

/-- An aligned, in-bounds store of a slice of the output view. -/
def WritableSlice {T : Type} [Inhabited T] (P : Prog T Nat Nat Loc Reg) (WL : Loc → Prop)
    (x : UInt64) (o w : ℕ) : Prop :=
  (P.env default).elems (.sp .global) w 1 x.toNat =
    some [(List.range w).map fun j => .heap 6 (o + j)] ∧
  ∀ j < w, WL (.heap 6 (o + j))

/-- Additional facts for byte views and 32-bit limbs. No padding of inputs
or outputs is required to make the proof fit a word-vector interface. -/
structure ByteAccess {T : Type} [Inhabited T] (P : Prog T Nat Nat Loc Reg) (WL : Loc → Prop)
    (n : ℕ) {a : ℕ} (ins : Fin a → ByteArray) (iD : UInt64) (inA : Fin a → UInt64)
    (outA : UInt64) : Prop where
  length : ∀ i, RdG P WL (off iD (16*i.val+8)) (UInt64.ofNat (ins i).size)
  byte : ∀ i j, j < (ins i).size →
    RdB P WL (inA i + UInt64.ofNat j) (UInt64.ofNat ((ins i).data.getD j 0).toNat)
  put : ∀ o w, 0 < w → w ∣ 8 → o % w = 0 → o + w ≤ n →
    WritableSlice P WL (outA + UInt64.ofNat o) o w

theorem byteLaunch_ctx {prog : PtxProgram} {C : List PInstr} {n0 n1 n2 n3 n4 n5 : String}
    (K : KernelOk prog.decoded C n0 n1 n2 n3 n4 n5)
    {N size Sc : ℕ} (wordsFit : 8 * N ≤ size) (params : List UInt64) {numIn : ℕ} (M : Fin numIn → ℕ)
    (inViews : Fin numIn → ByteArray) (hsz : ∀ i, 8 * M i ≤ (inViews i).size) (coins : ByteArray)
    (L : PtxHeapLayout numIn 1)
    (hL : AdmissiblePtxLayout params.length (fun i => (inViews i).size) (fun _ => 8)
      (fun _ => size) (fun _ => 8) Sc coins.size [] L)
    (initScratch : ℕ → Option (Fin 256)) (initOut : Fin 1 → ℕ → Option (Fin 256))
    (WL : Loc → Prop) (h6 : ∀ o < size, WL (.heap 6 o)) (hNoP : ∀ v j, ¬ WL (.byte v none j))
    (hNoH : ∀ k, k ≠ 3 → k ≠ 5 → k ≠ 6 → ∀ o, ¬ WL (.heap k o)) :
    (byteLaunch params inViews coins size Sc L initScratch initOut).Admits prog.decoded ∧
    CoinCtx ((byteLaunch params inViews coins size Sc L initScratch initOut).prog prog.decoded) WL C N params M inViews coins
      (UInt64.ofNat L.paramsAddr) (UInt64.ofNat L.inViewsDescAddr) (UInt64.ofNat L.outViewsDescAddr)
      (fun i => UInt64.ofNat (L.inAddrs i)) (UInt64.ofNat (L.outAddrs ⟨0, by decide⟩))
      (UInt64.ofNat L.coinsAddr) (UInt64.ofNat L.statusAddr) ∧
    ByteAccess ((byteLaunch params inViews coins size Sc L initScratch initOut).prog prog.decoded)
      WL size inViews (UInt64.ofNat L.inViewsDescAddr) (fun i => UInt64.ofNat (L.inAddrs i))
      (UInt64.ofNat (L.outAddrs ⟨0, by decide⟩)) ∧
    LaunchFacts ((byteLaunch params inViews coins size Sc L initScratch initOut).prog prog.decoded) WL prog.decoded n3 Sc
      L.scratchAddr L.statusAddr := by
  set inAligns : Fin numIn → ℕ := fun _ => 8
  set outSizes : Fin 1 → ℕ := fun _ => size
  set outAligns : Fin 1 → ℕ := fun _ => 8
  let ℓ := byteLaunch params inViews coins size Sc L initScratch initOut
  let P := ℓ.prog prog.decoded
  have hAdm : ℓ.Admits prog.decoded :=
    abiLaunch_admits prog.decoded K.params K.onlyP K.ext K.dirs K.peers params inViews coins
      outSizes inAligns outAligns Sc L hL initScratch initOut
  obtain ⟨⟨A0, hA0, hA0Base, hA0Sz, hA0Init⟩,
          ⟨A1, hA1, hA1Base, hA1Sz, hA1Init⟩,
          ⟨A2, hA2, hA2Base, hA2Sz, hA2Init⟩,
          ⟨A4, hA4, hA4Base, hA4Sz, hA4Init⟩, ⟨A5, hA5, hA5Base, hA5Sz, hA5Init⟩, hAOut⟩ :=
    abiLaunch_alloc_fixed (d := prog.decoded) params inViews coins outSizes Sc L initScratch initOut
  obtain ⟨A6, hA6, hA6Base, hA6Sz⟩ := hAOut ⟨0, by decide⟩
  have hnd := K.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45, _⟩ := hnd
  obtain ⟨hInitP0, hInitP1, hInitP2, hInitP4, hInitP5⟩ :=
    prog_init_params_six (d := prog.decoded) (ℓ := ℓ) K.names rfl
      h01 h02 h12 h05 h15 h25 h35 h45 h04 h14 h24 h34
  obtain ⟨_, hpHi, hpAl⟩ := hL.params_bounds
  obtain ⟨_, hiHi, hiAl⟩ := hL.inDesc_bounds
  obtain ⟨_, hoHi, hoAl⟩ := hL.outDesc_bounds
  have hOutHi : L.outAddrs ⟨0, by decide⟩ + size < 2 ^ 48 := (hL.out_bounds ⟨0, by decide⟩).2.1
  have hOutAl : L.outAddrs ⟨0, by decide⟩ % 8 = 0 := (hL.out_bounds ⟨0, by decide⟩).2.2
  obtain ⟨_, hcHi, hcAl⟩ := hL.coins_bounds
  obtain ⟨_, hsHi, hsAl⟩ := hL.status_bounds
  obtain ⟨_, hcAHi, hcAAl⟩ := hL.scratch_bounds
  have hEnvEq : P.env default = ℓ.env prog.decoded 0 0 := rfl
  have hCode : (P.env default).code = C := K.body
  -- one word of an allocation
  have hElw : ∀ {i : ℕ} {A : Alloc} (_ : ℓ.allocs[i]? = some A) (w o : ℕ), 0 < w → (A.base + o) % w = 0 →
      o + w ≤ A.size →
      (P.env default).elems (.sp .global) w 1 (A.base + o) =
        some [(List.range w).map fun j => .heap i (o + j)] := by
    intro i A hA w o hw hb hs
    rw [hEnvEq]
    have h := env_elems_global_alloc K.onlyP K.ext hAdm hA (width := w) (addr := A.base + o)
      hw hb (by omega) (by omega)
    simpa [Nat.add_sub_cancel_left] using h
  have hEl : ∀ {i : ℕ} {A : Alloc} (_ : ℓ.allocs[i]? = some A) (o : ℕ), A.base % 8 = 0 → o % 8 = 0 →
      o + 8 ≤ A.size → A.base + A.size < 2 ^ 64 →
      (P.env default).elems (.sp .global) 8 1 (A.base + o) =
        some [(List.range 8).map fun j => .heap i (o + j)] :=
    fun hA o hb ho hs _ => hElw hA 8 o (by decide) (by omega) hs
  have hCtx : Ctx P WL C N params M inViews (UInt64.ofNat L.paramsAddr) (UInt64.ofNat L.inViewsDescAddr)
      (UInt64.ofNat L.outViewsDescAddr) (fun i => UInt64.ofNat (L.inAddrs i))
      (UInt64.ofNat (L.outAddrs ⟨0, by decide⟩)) := by
    refine ⟨hCode, ⟨n0, ?_, fun _ _ => hNoP _ _, fun j _ => ?_⟩, ⟨n1, ?_, fun _ _ => hNoP _ _, fun j _ => ?_⟩,
      ⟨n2, ?_, fun _ _ => hNoP _ _, fun j _ => ?_⟩, fun i hi => ?_, fun i hi => ?_,
      fun i => ?_, ?_, fun i k hk => ?_, fun k hk => ?_⟩
    · rw [toNat_ofNat_lt (by decide), hEnvEq, env_elems_param_eq K.ext]; dsimp only; rw [K.loc0, K.loc0B]
    · rw [toNat_ofNat_lt (by omega)]; exact hInitP0 j
    · rw [toNat_ofNat_lt (by decide), hEnvEq, env_elems_param_eq K.ext]; dsimp only; rw [K.loc1, K.loc1B]
    · rw [toNat_ofNat_lt (by omega)]; exact hInitP1 j
    · rw [toNat_ofNat_lt (by decide), hEnvEq, env_elems_param_eq K.ext]; dsimp only; rw [K.loc2, K.loc2B]
    · rw [toNat_ofNat_lt (by omega)]; exact hInitP2 j
    · refine ⟨0, 8 * i, ?_, fun _ _ => hNoH 0 (by decide) (by decide) (by decide) _, hA0Init i hi⟩
      rw [off_eq, add_ofNat_toNat (by omega), ← hA0Base]
      exact hEl hA0 (8 * i) (by omega) (by omega) (by omega) (by omega)
    · refine ⟨0, 8 * i, ?_, fun _ _ => hNoH 0 (by decide) (by decide) (by decide) _, ?_⟩
      · rw [off_eq, add_ofNat_toNat (by omega), ← hA0Base]
        exact hElw hA0 4 (8 * i) (by decide) (by omega) (by omega)
      · intro j hj
        rw [hA0Init i hi j (by omega), low32_toNat]
        congr 1
        interval_cases j <;> norm_num [bits] <;> omega
    · have := i.isLt
      refine ⟨1, 16 * i.val, ?_, fun _ _ => hNoH 1 (by decide) (by decide) (by decide) _, fun j hj => ?_⟩
      · rw [off_eq, add_ofNat_toNat (by omega), ← hA1Base]
        exact hEl hA1 (16 * i.val) (by omega) (by omega) (by omega) (by omega)
      · rw [toNat_ofNat_lt (by have := (hL.in_bounds i).2.1; omega)]; exact hA1Init i j hj
    · refine ⟨2, 0, ?_, fun _ _ => hNoH 2 (by decide) (by decide) (by decide) _, fun j hj => ?_⟩
      · rw [toNat_ofNat_lt (by omega), ← hA2Base]
        exact hEl hA2 0 (by omega) (by omega) (by omega) (by omega)
      · rw [toNat_ofNat_lt (by omega)]
        simpa using hA2Init ⟨0, by decide⟩ j hj
    · obtain ⟨A, hA, hB, hS, hI⟩ :=
        abiLaunch_alloc_in (d := prog.decoded) params inViews coins outSizes inAligns outAligns Sc L hL
          initScratch initOut i
      obtain ⟨_, hHi, hAl⟩ := hL.in_bounds i
      have hszi := hsz i
      have hAl' : L.inAddrs i % 8 = 0 := hAl
      refine ⟨6 + 1 + i.val, 8 * k, ?_, fun _ _ => hNoH _ (by omega) (by omega) (by omega) _, fun j hj => ?_⟩
      · rw [add_ofNat_toNat (by omega), ← hB]
        exact hEl hA (8 * k) (by omega) (by omega) (by omega) (by omega)
      · have hRd : readU64LE (inViews i) (8 * k) = some (wordAt (inViews i) k) := by
          have hlen : 8 * k + 8 ≤ (inViews i).data.size := by
            change 8 * k + 8 ≤ (inViews i).size; omega
          unfold wordAt readU64LE; rw [dite_eq_left hlen]; rfl
        obtain ⟨_, hb⟩ := readU64LE_byte_bits hRd j hj
        exact (hI (8 * k + j) (by omega)).trans (congrArg Val.num hb)
    · refine ⟨?_, fun j hj => h6 (8 * k + j) (by omega)⟩
      have hS : A6.size = size := hA6Sz
      rw [add_ofNat_toNat (by omega), ← hA6Base]
      exact hEl hA6 (8 * k) (by omega) (by omega) (by omega) (by omega)
  have hCoin : CoinCtx P WL C N params M inViews coins (UInt64.ofNat L.paramsAddr)
      (UInt64.ofNat L.inViewsDescAddr) (UInt64.ofNat L.outViewsDescAddr)
      (fun i => UInt64.ofNat (L.inAddrs i)) (UInt64.ofNat (L.outAddrs ⟨0, by decide⟩))
      (UInt64.ofNat L.coinsAddr) (UInt64.ofNat L.statusAddr) := by
    refine ⟨hCtx, ⟨n4, ?_, fun _ _ => hNoP _ _, fun j _ => ?_⟩, ⟨n5, ?_, fun _ _ => hNoP _ _, fun j _ => ?_⟩,
      fun i hi => ?_, fun k hk => ?_⟩
    · rw [toNat_ofNat_lt (by decide), hEnvEq, env_elems_param_eq K.ext]; dsimp only; rw [K.loc4, K.loc4B]
    · rw [toNat_ofNat_lt (by omega)]; exact hInitP4 j
    · rw [toNat_ofNat_lt (by decide), hEnvEq, env_elems_param_eq K.ext]; dsimp only; rw [K.loc5, K.loc5B]
    · rw [toNat_ofNat_lt (by omega)]; exact hInitP5 j
    · refine ⟨4, i, coins.data.getD i 0, ?_, hNoH 4 (by decide) (by decide) (by decide) _, ?_, rfl⟩
      · rw [add_ofNat_toNat (by omega), ← hA4Base]
        exact hElw hA4 1 i (by decide) (Nat.mod_one _) (by omega)
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show i < coins.data.size from hi),
          Option.getD_some]
        exact hA4Init i hi
    · refine ⟨4, 8 * k, ?_, fun _ _ => hNoH 4 (by decide) (by decide) (by decide) _, fun j hj => ?_⟩
      · rw [add_ofNat_toNat (by omega), ← hA4Base]
        exact hEl hA4 (8 * k) (by omega) (by omega) (by omega) (by omega)
      · have hRd : readU64LE coins (8 * k) = some (wordAt coins k) := by
          have hlen : 8 * k + 8 ≤ coins.data.size := hk
          unfold wordAt readU64LE; rw [dite_eq_left hlen]; rfl
        obtain ⟨_, hb⟩ := readU64LE_byte_bits hRd j hj
        exact (hA4Init (8 * k + j) (by omega)).trans (congrArg Val.num hb)
  have hByte : ByteAccess P WL size inViews (UInt64.ofNat L.inViewsDescAddr)
      (fun i => UInt64.ofNat (L.inAddrs i)) (UInt64.ofNat (L.outAddrs ⟨0, by decide⟩)) := by
    constructor
    · intro i
      have := i.isLt
      refine ⟨1, 16 * i.val + 8, ?_, fun _ _ => hNoH 1 (by decide) (by decide) (by decide) _, ?_⟩
      · rw [off_eq, add_ofNat_toNat (by omega), ← hA1Base]
        exact hEl hA1 _ (by omega) (by omega) (by omega) (by omega)
      · intro j hj
        rw [toNat_ofNat_lt (by have := (hL.in_bounds i).2.1; omega)]
        change ℓ.init prog.decoded (.heap 1 (16 * i.val + 8 + j)) = _
        simp only [KLaunch.init, Loc.init, ℓ, abiLaunch, List.append_assoc, List.cons_append,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
        have hdiv : (16 * i.val + 8 + j) / 16 = i.val := by omega
        have hmod : (16 * i.val + 8 + j) % 16 = 8+j := by omega
        simp only [hdiv, hmod, i.isLt, ↓reduceDIte, show ¬ 8+j < 8 by omega,
          ↓reduceIte, Nat.add_sub_cancel_left]
        change Val.num (((inViews i).size >>> (8 * j)) % 256) = _
        rw [Nat.shiftRight_eq_div_pow]; rfl
    · intro i k hk
      obtain ⟨A, hA, hB, hS, hI⟩ :=
        abiLaunch_alloc_in (d := prog.decoded) params inViews coins outSizes inAligns outAligns Sc L hL
          initScratch initOut i
      have hHi := (hL.in_bounds i).2.1
      refine ⟨6 + 1 + i.val, k, (inViews i).data.getD k 0, ?_,
        hNoH _ (by omega) (by omega) (by omega) _, ?_, rfl⟩
      · rw [add_ofNat_toNat (by omega), ← hB]
        exact hElw hA 1 k (by decide) (Nat.mod_one _) (by omega)
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
          (show k < (inViews i).data.size from hk), Option.getD_some]
        exact hI k hk
    · intro o w hw hd ho hend
      have hS : A6.size = size := hA6Sz
      refine ⟨?_, fun j hj => h6 _ (by omega)⟩
      rw [add_ofNat_toNat (by omega), ← hA6Base]
      exact hElw hA6 w o hw (Nat.mod_eq_zero_of_dvd
        (dvd_add (dvd_trans hd (Nat.dvd_of_mod_eq_zero (by omega))) (Nat.dvd_of_mod_eq_zero ho))) (by omega)
  refine ⟨hAdm, hCoin, hByte, ⟨by omega, ?_, fun j hj => hA5Init j hj, fun k hk => ?_, fun S3 => ?_⟩⟩
  · have h := hElw hA5 4 0 (by decide) (by omega) (by omega)
    simpa [hA5Base] using h
  · have hA3 : ℓ.allocs[3]? = some ⟨L.scratchAddr, Sc, _⟩ := rfl
    rw [add_ofNat_toNat (by omega)]
    exact hElw hA3 8 (8 * k) (by decide) (by dsimp only; omega) hk
  · refine ⟨n3, ?_, fun _ _ => hNoP _ _, fun j _ => ?_⟩
    · rw [toNat_ofNat_lt (by decide), hEnvEq, env_elems_param_eq K.ext]; dsimp only; rw [S3.loc3, S3.loc3B]
    · rw [toNat_ofNat_lt (by omega)]
      exact prog_init_param3 (d := prog.decoded) (ℓ := ℓ) K.names rfl h03 h13 h23 j

theorem launch_ctx {prog : PtxProgram} {C : List PInstr} {n0 n1 n2 n3 n4 n5 : String}
    (K : KernelOk prog.decoded C n0 n1 n2 n3 n4 n5)
    {N Sc : ℕ} (params : List UInt64) {numIn : ℕ} (M : Fin numIn → ℕ)
    (inViews : Fin numIn → ByteArray) (hsz : ∀ i, (inViews i).size = 8 * M i) (coins : ByteArray)
    (L : PtxHeapLayout numIn 1)
    (hL : AdmissiblePtxLayout params.length (fun i => (inViews i).size) (fun _ => 8)
      (fun _ => 8 * N) (fun _ => 8) Sc coins.size [] L)
    (initScratch : ℕ → Option (Fin 256)) (initOut : Fin 1 → ℕ → Option (Fin 256))
    (WL : Loc → Prop) (h6 : ∀ o < 8 * N, WL (.heap 6 o)) (hNoP : ∀ v j, ¬ WL (.byte v none j))
    (hNoH : ∀ k, k ≠ 3 → k ≠ 5 → k ≠ 6 → ∀ o, ¬ WL (.heap k o)) :
    (launch1 params inViews coins N Sc L initScratch initOut).Admits prog.decoded ∧
    CoinCtx ((launch1 params inViews coins N Sc L initScratch initOut).prog prog.decoded) WL C N params M inViews coins
      (UInt64.ofNat L.paramsAddr) (UInt64.ofNat L.inViewsDescAddr) (UInt64.ofNat L.outViewsDescAddr)
      (fun i => UInt64.ofNat (L.inAddrs i)) (UInt64.ofNat (L.outAddrs ⟨0, by decide⟩))
      (UInt64.ofNat L.coinsAddr) (UInt64.ofNat L.statusAddr) ∧
    LaunchFacts ((launch1 params inViews coins N Sc L initScratch initOut).prog prog.decoded) WL prog.decoded n3 Sc
      L.scratchAddr L.statusAddr := by
  obtain ⟨h, X, _, F⟩ := byteLaunch_ctx K (N := N) (size := 8*N) le_rfl params M inViews
    (fun i => (hsz i).symm.le) coins L hL initScratch initOut WL h6 hNoP hNoH
  exact ⟨h, X, F⟩

/-- The last optional status store followed by exit. Some ABI kernels
explicitly write zero, while others leave the successful initial status alone. -/
def Epilogue (C : List PInstr) (sA : UInt64) (status : UInt32) (store : Bool)
    (e : ℕ) (ρ : SymRegs) : Prop :=
  (status = 0 ∧ store = false ∧ C[e]? = some (none, .exit)) ∨
  (store = true ∧ (status = 0 ∨ status = 1) ∧
    ∃ a b, C[e]? = some (none, .st .weak (.sp .global) 4 a [b]) ∧
      symSrc ρ a = some sA ∧ symSrc ρ b = some status.toUInt64 ∧ C[e + 1]? = some (none, .exit))

/-- The bytes at offsets below n have each been written exactly once.
A segment is independent of the ordering and width of the stores. -/
def Covers {T : Type} [Inhabited T] [Subsingleton T] (P : Prog T Nat Nat Loc Reg)
    (WL : Loc → Prop) (s z : TState Reg) (n : ℕ) (value : ℕ → UInt8) : Prop :=
  ∃ seg : PtxSeg P 1 WL s z (fun l => ∃ j < n, l = .heap 6 j),
    ∀ o < n, HasWrite seg.tr 6 o (value o)

/-- An ABI launch with arbitrary byte views, covering the entire output. -/
theorem terminates_of_bytes {prog : PtxProgram} {C : List PInstr} {n0 n1 n2 n3 n4 n5 : String}
    (K : KernelOk prog.decoded C n0 n1 n2 n3 n4 n5)
    {N size : ℕ} (fits : 8*N ≤ size) (params : List UInt64) {numIn : ℕ} (M : Fin numIn → ℕ)
    (inViews : Fin numIn → ByteArray) (hsz : ∀ i, 8 * M i ≤ (inViews i).size) (coins : ByteArray) (status : UInt32)
    (store : Bool) (outB : ℕ → UInt8) (outBa : ByteArray) (hOutSz : outBa.size = size)
    (hOutB : ∀ o (ho : o < outBa.data.size), outBa.data[o] =
      outB o)
    (hRun : ∀ {T : Type} [Subsingleton T] [Inhabited T] (P : Prog T Nat Nat Loc Reg)
      (WL : Loc → Prop) (pA iD oD : UInt64) (inA : Fin numIn → UInt64) (outA cA sA : UInt64),
      CoinCtx P WL C N params M inViews coins pA iD oD inA outA cA sA →
      ByteAccess P WL size inViews iD inA outA →
      ∀ st, Abs st 0 [] → ∃ st' e ρ, Covers P WL st st' size outB ∧
        Abs st' e ρ ∧ Epilogue C sA status store e ρ) :
    ptxSemantics.Terminates prog (some singleThreadPtxConfig) params numIn 1 inViews (fun _ => 8)
      coins (fun _ => size) (fun _ => 8) 0 [] status (fun _ => outBa) := by
  refine ⟨singleThreadPtxConfig, rfl, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro L hL initScratch initOut
  let WL : Loc → Prop := fun l => (∃ o < size, l = .heap 6 o) ∨ (store = true ∧ ∃ j < 4, l = .heap 5 j)
  obtain ⟨hAdm, hCoin, hByte, hF⟩ := byteLaunch_ctx K fits params M inViews hsz coins L hL initScratch initOut WL
    (fun o ho => Or.inl ⟨o, ho, rfl⟩) (by rintro v j (⟨_, _, h⟩ | ⟨_, _, _, h⟩) <;> cases h) (by
      rintro k _ h5 h6 o (⟨_, _, h⟩ | ⟨_, _, _, h⟩) <;> injection h with hk
      · exact h6 hk
      · exact h5 hk)
  set outSizes : Fin 1 → ℕ := fun _ => size
  let ℓ := byteLaunch params inViews coins size 0 L initScratch initOut
  let P := ℓ.prog prog.decoded
  have hCode : (P.env default).code = C := K.body
  obtain ⟨st', e, ρ, ⟨seg, hW⟩, habs, hend⟩ := hRun P WL _ _ _ _ _ _ _ hCoin hByte (P.env default).start
    ⟨rfl, rfl, fun _ _ h => by cases h⟩
  -- the final instructions: optional status store, then `exit`
  have hFin : ∃ (W : Loc → Prop) (s2 : TState Reg) (seg2 : PtxSeg P 1 WL st' s2 W),
      s2.pc = (P.env default).code.length ∧ (∀ l, W l → ∃ j, l = .heap 5 j) ∧
      ∀ k : Fin 4, HasWrite seg2.tr 5 k.val ((status >>> UInt32.ofNat (8 * k.val) &&& 0xFF).toUInt8) ∨
        (¬ WL (.heap 5 k.val) ∧ P.init (.heap 5 k.val) =
          .num ((status >>> UInt32.ofNat (8 * k.val) &&& 0xFF).toUInt8).toNat) := by
    rcases hend with ⟨rfl, rfl, hx⟩ | ⟨rfl, hs, a, b, hst, ha, hb, hx⟩
    · refine ⟨_, _, PtxSeg.exit habs.1 (by rw [hCode, habs.2.1]; exact hx), rfl, fun _ h => h.elim,
        fun k => Or.inr ⟨?_, ?_⟩⟩
      · rintro (⟨_, _, h⟩ | ⟨h, _⟩)
        · injection h with h; exact absurd h (by decide)
        · cases h
      · have h0 : ((0 : UInt32) >>> UInt32.ofNat (8 * k.val) &&& 255).toUInt8.toNat = 0 := by
          have hk4 := k.isLt; interval_cases k.val <;> decide
        rw [h0]; exact hF.statusInit k.val k.isLt
    · have hc : (P.env default).code[st'.pc]? = some (none, .st .weak (.sp .global) 4 a [b]) := by
        rw [hCode, habs.2.1]; exact hst
      have ha' := symSrc_sound (P := P) habs ha
      have hb' := symSrc_sound (P := P) habs hb
      rw [UInt32.toNat_toUInt64] at hb'
      have hE : (P.env default).elems (.sp .global) 4 1 (UInt64.ofNat L.statusAddr).toNat =
          some [(List.range 4).map fun j => .heap 5 j] := by
        rw [toNat_ofNat_lt (by have := hF.stA_lt; omega)]; exact hF.status
      have hWs : ∀ j < 4, WL (.heap 5 j) := fun j hj => Or.inr ⟨by decide, j, hj, rfl⟩
      have segE : PtxSeg P 1 WL st'.adv { st'.adv with pc := (P.env default).code.length } (fun _ => False) :=
        PtxSeg.exit habs.1 (by
          rw [hCode, show st'.adv.pc = e + 1 from congrArg (· + 1) habs.2.1]; exact hx)
      refine ⟨_, _, (PtxSeg.stHeap32 habs.1 hc ha' hb' hE (by decide) hWs).trans segE (fun _ _ h => h.elim),
        rfl, ?_, fun k => Or.inl (HasWrite.append_left
          (stHeap32_hasWrite status hs habs.1 hc ha' hb' hE (by decide) hWs k))⟩
      rintro l (⟨j, _, rfl⟩ | h)
      · exact ⟨j, rfl⟩
      · exact h.elim
  obtain ⟨W, s2, seg2, hpc, hWn, hSt⟩ := hFin
  let segAll := seg.trans seg2 (by
    rintro l ⟨_, _, rfl⟩ h
    obtain ⟨_, h⟩ := hWn _ h
    injection h with h; exact absurd h (by decide))
  have spec : SingleThreadPtxSpec P 1 outSizes status (fun _ => outBa) :=
    segAll.toSpec (by rw [show (P.env default).code = prog.decoded.body from rfl]; exact K.simple) hpc
      (fun k => (hSt k).imp_left fun h => HasWrite.append_right h)
      (fun ⟨j, hj⟩ => by
        obtain rfl : j = 0 := by omega
        refine ⟨hOutSz, fun o ho => Or.inl ?_⟩
        have ho' : o < size := ho
        have hw := hW o ho'
        have hlt : o < outBa.data.size := by change o < outBa.size; omega
        rw [← hOutB o hlt] at hw
        exact HasWrite.append_left hw)
      (prog_init_ok prog.decoded ℓ)
      (prog_space_ok prog.decoded ℓ)
  exact ⟨hAdm, spec.to_exec_bundle⟩

/-- Inputs of `M i` words and one output of `N` words. -/
theorem terminates_of_reach_sized {prog : PtxProgram} {C : List PInstr} {n0 n1 n2 n3 n4 n5 : String}
    (K : KernelOk prog.decoded C n0 n1 n2 n3 n4 n5)
    {N : ℕ} (params : List UInt64) {numIn : ℕ} (M : Fin numIn → ℕ)
    (inViews : Fin numIn → ByteArray) (hsz : ∀ i, (inViews i).size = 8 * M i) (coins : ByteArray) (status : UInt32)
    (outW : ℕ → UInt64) (outBa : ByteArray) (hOutSz : outBa.size = 8 * N)
    (hOutB : ∀ o (ho : o < outBa.data.size), outBa.data[o] =
      (((outW (o / 8) >>> UInt64.ofNat (8 * (o % 8))) &&& 0xFF).toUInt8))
    (hRun : ∀ {T : Type} [Subsingleton T] [Inhabited T] (P : Prog T Nat Nat Loc Reg)
      (WL : Loc → Prop) (pA iD oD : UInt64) (inA : Fin numIn → UInt64) (outA cA sA : UInt64),
      CoinCtx P WL C N params M inViews coins pA iD oD inA outA cA sA →
      ∀ st, Abs st 0 [] → ∃ st' e ρ, Reach P WL st st' ((List.range N).map fun k => (k, outW k)) ∧
        Abs st' e ρ ∧ Ends C sA status e ρ) :
    ptxSemantics.Terminates prog (some singleThreadPtxConfig) params numIn 1 inViews (fun _ => 8)
      coins (fun _ => 8 * N) (fun _ => 8) 0 [] status (fun _ => outBa) := by
  refine terminates_of_bytes K (size := 8*N) le_rfl params M inViews (fun i => (hsz i).symm.le)
    coins status (decide (status ≠ 0))
    (fun o => ((outW (o / 8) >>> UInt64.ofNat (8 * (o % 8))) &&& 0xFF).toUInt8)
    outBa hOutSz hOutB ?_
  intro T _ _ P WL pA iD oD inA outA cA sA X _ st h
  obtain ⟨z, e, ρ, ⟨seg, hW⟩, hz, hend⟩ := hRun P WL pA iD oD inA outA cA sA X st h
  refine ⟨z, e, ρ, ?_, hz, ?_⟩
  · refine ⟨seg.weakenWritten ?_, ?_⟩
    · rintro l ⟨⟨k,v⟩, hk, j, hj, rfl⟩
      simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hk
      obtain ⟨i, hi, rfl, rfl⟩ := hk
      exact ⟨_, by dsimp only; omega, rfl⟩
    · intro o ho
      have hw := hW (o / 8, outW (o / 8))
        (List.mem_map.mpr ⟨o / 8, List.mem_range.mpr (by omega), rfl⟩) (o % 8) (by omega)
      rw [show 8 * (o / 8, outW (o / 8)).1 + o % 8 = o by dsimp only; omega] at hw
      exact hw
  · rcases hend with ⟨rfl, hx⟩ | ⟨rfl, a, b, hst, ha, hb, hx⟩
    · exact .inl ⟨rfl, by decide, hx⟩
    · exact .inr ⟨by decide, .inr rfl, a, b, hst, ha, hb, hx⟩

/-- Inputs and output of `N` words. -/
theorem terminates_of_reach_coins {prog : PtxProgram} {C : List PInstr} {n0 n1 n2 n3 n4 n5 : String}
    (K : KernelOk prog.decoded C n0 n1 n2 n3 n4 n5)
    {N : ℕ} (params : List UInt64) {numIn : ℕ}
    (inViews : Fin numIn → ByteArray) (hsz : ∀ i, (inViews i).size = 8 * N) (coins : ByteArray) (status : UInt32)
    (outW : ℕ → UInt64) (outBa : ByteArray) (hOutSz : outBa.size = 8 * N)
    (hOutB : ∀ o (ho : o < outBa.data.size), outBa.data[o] =
      (((outW (o / 8) >>> UInt64.ofNat (8 * (o % 8))) &&& 0xFF).toUInt8))
    (hRun : ∀ {T : Type} [Subsingleton T] [Inhabited T] (P : Prog T Nat Nat Loc Reg)
      (WL : Loc → Prop) (pA iD oD : UInt64) (inA : Fin numIn → UInt64) (outA cA sA : UInt64),
      CoinCtx P WL C N params (fun _ => N) inViews coins pA iD oD inA outA cA sA →
      ∀ st, Abs st 0 [] → ∃ st' e ρ, Reach P WL st st' ((List.range N).map fun k => (k, outW k)) ∧
        Abs st' e ρ ∧ Ends C sA status e ρ) :
    ptxSemantics.Terminates prog (some singleThreadPtxConfig) params numIn 1 inViews (fun _ => 8)
      coins (fun _ => 8 * N) (fun _ => 8) 0 [] status (fun _ => outBa) :=
  terminates_of_reach_sized K params _ inViews hsz coins status outW outBa hOutSz hOutB hRun

/-- Deterministic kernels: no coins, status `0`. -/
theorem terminates_of_reach {prog : PtxProgram} {C : List PInstr} {n0 n1 n2 n3 n4 n5 : String}
    (K : KernelOk prog.decoded C n0 n1 n2 n3 n4 n5)
    {N : ℕ} (params : List UInt64) {numIn : ℕ} (inViews : Fin numIn → ByteArray)
    (hsz : ∀ i, (inViews i).size = 8 * N)
    (outW : ℕ → UInt64) (outBa : ByteArray) (hOutSz : outBa.size = 8 * N)
    (hOutB : ∀ o (ho : o < outBa.data.size), outBa.data[o] =
      (((outW (o / 8) >>> UInt64.ofNat (8 * (o % 8))) &&& 0xFF).toUInt8))
    (hRun : ∀ {T : Type} [Subsingleton T] [Inhabited T] (P : Prog T Nat Nat Loc Reg)
      (WL : Loc → Prop) (pA iD oD : UInt64) (inA : Fin numIn → UInt64) (outA : UInt64),
      Ctx P WL C N params (fun _ => N) inViews pA iD oD inA outA →
      ∀ st, Abs st 0 [] → ∃ st' e ρ, Reach P WL st st' ((List.range N).map fun k => (k, outW k)) ∧
        Abs st' e ρ ∧ C[e]? = some (none, .exit)) :
    ptxSemantics.Terminates prog (some singleThreadPtxConfig) params numIn 1 inViews (fun _ => 8)
      ByteArray.empty (fun _ => 8 * N) (fun _ => 8) 0 [] 0 (fun _ => outBa) :=
  terminates_of_reach_coins K params inViews hsz ByteArray.empty 0 outW outBa hOutSz hOutB
    fun P WL pA iD oD inA outA _ _ X st h => by
      obtain ⟨st', e, ρ, r, a, hx⟩ := hRun P WL pA iD oD inA outA X.toCtx st h
      exact ⟨st', e, ρ, r, a, Or.inl ⟨rfl, hx⟩⟩

/-! ## Facts shared by the kernels -/

section Shared

variable {T : Type} [Subsingleton T] [Inhabited T]

/-- Forget the most recently listed register. -/
theorem Abs.tail {st : TState Reg} {pc r : ℕ} {v : UInt64} {ρ : SymRegs}
    (h : Abs st pc ((r, v) :: ρ)) (hr : look ρ r = none) : Abs st pc ρ :=
  h.sub fun a x hx => by
    unfold look
    cases hb : Nat.beq r a
    · exact hx
    · obtain rfl := Nat.eq_of_beq_eq_true hb
      rw [hr] at hx; cases hx

/-- The `N = 0` guard of every kernel is false. -/
theorem nz_flag {N : ℕ} (h1 : 1 ≤ N) (h2 : N < 2 ^ 32) :
    (if UInt64.ofNat N = UInt64.ofNat 0 then (1 : UInt64) else 0) = 0 := by
  refine ite_eq_right fun h0 => ?_
  have := congrArg UInt64.toNat h0
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- The latch comparison `k + 1 < N`. -/
theorem latch_flag {k N : ℕ} (hk : k < N) (hN : N < 2 ^ 32) :
    (if (UInt64.ofNat k + UInt64.ofNat 1).toNat < (UInt64.ofNat N).toNat then (1 : UInt64) else 0) =
      if k + 1 < N then 1 else 0 := by
  rw [idx_step]
  simp only [ofNat_lt_iff (show k + 1 < 2 ^ 64 by omega) (show N < 2 ^ 64 by omega)]

theorem hi64_comm (x y : UInt64) : hi64 x y = hi64 y x := by
  unfold hi64; rw [Nat.mul_comm]

theorem shl64_ofNat {n : ℕ} (h : n < 2 ^ 60) : shl64 (UInt64.ofNat n) (UInt64.ofNat 3) = UInt64.ofNat (8 * n) := by
  unfold shl64
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    show Nat.min ((UInt64.ofNat 3).toNat % 2 ^ 32) 64 = 3 by decide, Nat.shiftLeft_eq,
    show n * 2 ^ 3 = 8 * n by omega, Nat.mod_eq_of_lt (by omega)]

theorem shl64_one (x : UInt64) : shl64 x (UInt64.ofNat 1) = x + x := by
  apply UInt64.toNat_inj.mp
  unfold shl64
  rw [show Nat.min ((UInt64.ofNat 1).toNat % 2 ^ 32) 64 = 1 by decide, Nat.shiftLeft_eq,
    UInt64.toNat_ofNat', Nat.mod_mod, UInt64.toNat_add, show x.toNat * 2 ^ 1 = x.toNat + x.toNat by omega]

/-- Descending pointers: step. -/
theorem ptr_down (x : UInt64) (j : ℕ) :
    x - UInt64.ofNat (8 * j) + UInt64.ofNat 18446744073709551608 = x - UInt64.ofNat (8 * (j + 1)) := by
  have h : UInt64.ofNat 18446744073709551608 = - UInt64.ofNat 8 := by decide
  rw [h, Nat.mul_succ, UInt64.ofNat_add]
  generalize UInt64.ofNat 8 = e
  rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.neg_add, UInt64.sub_eq_add_neg,
    UInt64.add_assoc]

/-- Descending pointers: address. -/
theorem ptr_sub (x : UInt64) {m j : ℕ} (h : j ≤ m) :
    x + UInt64.ofNat (8 * m) - UInt64.ofNat (8 * j) = x + UInt64.ofNat (8 * (m - j)) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, show 8 * (j + i) = 8 * i + 8 * j by omega, UInt64.ofNat_add,
    ← UInt64.add_assoc, UInt64.add_sub_cancel]

/-- The remainder block after a single-word product. -/
theorem rem_word (p s d v x : UInt64) :
    remU128NormLimb (hi64 x p) (x * p) s d v = remWord64 p s d v x := rfl

/-- The remainder block after a two-word product. -/
theorem rem_mul (p s d v x y : UInt64) :
    remU128NormLimb (hi64 (x * y) p + hi64 x y * p) (x * y * p) s d v = mulRemWord64 p s d v x y := by
  rw [UInt64.add_comm]; rfl

theorem rem_mul' (p s d v x y : UInt64) :
    remU128NormLimb (hi64 (x * y) p + hi64 y x * p) (x * y * p) s d v = mulRemWord64 p s d v x y := by
  rw [hi64_comm y x, rem_mul]

theorem mod_mod_eq {x q q' : ℕ} (h : q' = q) : x % q = x % q % q' := by
  subst h; exact (Nat.mod_mod _ _).symm

end Shared

/-! ## Closing tactic for `wp` goals -/

/-- Close a `Live` goal by computing each lookup. -/
macro "live" : tactic => `(tactic| repeat first | exact trivial | refine And.intro rfl ?_)

end PtxSym
