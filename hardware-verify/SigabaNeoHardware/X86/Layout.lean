import SigabaNeoHardware.X86.Elf

namespace SigabaNeo.Hardware.X86

open scoped BigOperators

private theorem alignUp_ge (x a : ℕ) : x ≤ alignUp x a := by
  unfold alignUp
  split_ifs with h
  · omega
  · have ha : 0 < a := Nat.pos_of_ne_zero h
    have hdiv := Nat.div_add_mod (x + a - 1) a
    have hmod := Nat.mod_lt (x + a - 1) ha
    rw [Nat.mul_comm] at hdiv
    omega

private theorem alignUp_le (x a : ℕ) (ha : 0 < a) : alignUp x a ≤ x + a := by
  unfold alignUp
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp only [hne, ↓reduceIte]
  have := Nat.div_mul_le_self (x + a - 1) a
  omega

private theorem alignUp_dvd (x a : ℕ) (ha : 0 < a) : alignUp x a % a = 0 := by
  unfold alignUp
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp only [hne, ↓reduceIte]
  exact Nat.mul_mod_left _ _

/-- Reserve 1 MiB for local stack in every admissible x86-64 execution layout. -/
def stackReserveBytes : ℕ := 1024 * 1024

/-- Address assignment for every region of an ABI v1 x86-64 opcode call. -/
structure X86MemLayout (numIn numOut : ℕ) where
  imageBase       : ℕ
  paramsAddr      : ℕ
  inViewsDescAddr : ℕ
  outViewsDescAddr : ℕ
  inAddrs         : Fin numIn → ℕ
  outAddrs        : Fin numOut → ℕ
  scratchAddr     : ℕ
  coinsAddr       : ℕ
  statusAddr      : ℕ
  stackBase       : ℕ

/-- Two half-open byte intervals `[a, a+la)` and `[b, b+lb)` are disjoint. -/
def DisjointRange (a la b lb : ℕ) : Prop :=
  la = 0 ∨ lb = 0 ∨ a + la ≤ b ∨ b + lb ≤ a

def inRange (addr base len : ℕ) : Prop :=
  base ≤ addr ∧ addr < base + len

/-- Admissibility of a memory layout for an ABI v1 call. -/
structure AdmissibleLayout {numIn numOut : ℕ}
    (prog : X86Program)
    (paramCount : ℕ)
    (inSizes : Fin numIn → ℕ)
    (inAligns : Fin numIn → ℕ)
    (outSizes : Fin numOut → ℕ)
    (outAligns : Fin numOut → ℕ)
    (scratchBytes coinBytes : ℕ)
    (allowedAliases : List (Fin numIn × Fin numOut))
    (L : X86MemLayout numIn numOut) : Prop where
  -- Canonical user-space bounds and alignments
  image_lo       : 4096 ≤ L.imageBase
  image_hi       : L.imageBase + prog.totalSize < 2 ^ 47
  image_align    : L.imageBase % 4096 = 0
  params_lo      : 4096 ≤ L.paramsAddr
  params_hi      : L.paramsAddr + paramCount * 8 < 2 ^ 47
  params_align   : L.paramsAddr % 8 = 0
  inDesc_lo      : 4096 ≤ L.inViewsDescAddr
  inDesc_hi      : L.inViewsDescAddr + numIn * 16 < 2 ^ 47
  inDesc_align   : L.inViewsDescAddr % 8 = 0
  outDesc_lo     : 4096 ≤ L.outViewsDescAddr
  outDesc_hi     : L.outViewsDescAddr + numOut * 16 < 2 ^ 47
  outDesc_align  : L.outViewsDescAddr % 8 = 0
  in_bounds      : ∀ i, 4096 ≤ L.inAddrs i ∧ L.inAddrs i + inSizes i < 2 ^ 47 ∧ L.inAddrs i % inAligns i = 0
  out_bounds     : ∀ j, 4096 ≤ L.outAddrs j ∧ L.outAddrs j + outSizes j < 2 ^ 47 ∧ L.outAddrs j % outAligns j = 0
  scratch_lo     : 4096 ≤ L.scratchAddr
  scratch_hi     : L.scratchAddr + scratchBytes < 2 ^ 47
  scratch_align  : L.scratchAddr % 16 = 0
  coins_lo       : (coinBytes = 0 ∧ L.coinsAddr = 0) ∨ 4096 ≤ L.coinsAddr
  coins_hi       : L.coinsAddr + coinBytes < 2 ^ 47
  coins_align    : L.coinsAddr % 8 = 0
  status_lo      : 4096 ≤ L.statusAddr
  status_hi      : L.statusAddr + 4 < 2 ^ 47
  status_align   : L.statusAddr % 4 = 0
  stack_lo       : 4096 ≤ L.stackBase
  stack_hi       : L.stackBase + stackReserveBytes < 2 ^ 47
  stack_align    : L.stackBase % 16 = 0
  -- Pairwise disjointness of fixed system regions
  sys_disjoint :
    let fixed : List (ℕ × ℕ) := [
      (L.imageBase, prog.totalSize),
      (L.paramsAddr, paramCount * 8),
      (L.inViewsDescAddr, numIn * 16),
      (L.outViewsDescAddr, numOut * 16),
      (L.scratchAddr, scratchBytes),
      (L.coinsAddr, coinBytes),
      (L.statusAddr, 4),
      (L.stackBase, stackReserveBytes)
    ]
    (∀ a b, a < fixed.length → b < fixed.length → a ≠ b →
      DisjointRange (fixed[a]!).1 (fixed[a]!).2 (fixed[b]!).1 (fixed[b]!).2) ∧
    (∀ i, ∀ r ∈ fixed, DisjointRange (L.inAddrs i) (inSizes i) r.1 r.2) ∧
    (∀ j, ∀ r ∈ fixed, DisjointRange (L.outAddrs j) (outSizes j) r.1 r.2)
  -- Distinct outputs are always pairwise disjoint
  out_disjoint : ∀ j₁ j₂ : Fin numOut, j₁ ≠ j₂ →
    DisjointRange (L.outAddrs j₁) (outSizes j₁) (L.outAddrs j₂) (outSizes j₂)
  -- Inputs vs outputs: either disjoint, or exact allowed alias
  in_out_alias : ∀ (i : Fin numIn) (j : Fin numOut),
    DisjointRange (L.inAddrs i) (inSizes i) (L.outAddrs j) (outSizes j) ∨
    ((i, j) ∈ allowedAliases ∧ L.inAddrs i = L.outAddrs j ∧ inSizes i = outSizes j)

/-- Sequentially place `n` disjoint aligned buffers starting from `base`. -/
private def placeSeq (base : ℕ) : (n : ℕ) → (Fin n → ℕ) → (Fin n → ℕ) → (Fin n → ℕ) × ℕ
  | 0, _, _ => (Fin.elim0, base)
  | n + 1, sz, al =>
    let a0 := alignUp base (al 0)
    let next := a0 + sz 0
    let (rest, endAddr) := placeSeq next n (fun i => sz i.succ) (fun i => al i.succ)
    (Fin.cases a0 rest, endAddr)

private theorem placeSeq_spec (base : ℕ) :
    ∀ (n : ℕ) (sz al : Fin n → ℕ),
      (∀ i, 0 < al i) →
      let res := placeSeq base n sz al
      base ≤ res.2 ∧
      res.2 ≤ base + ∑ i : Fin n, (sz i + al i) ∧
      (∀ i, base ≤ res.1 i ∧ res.1 i + sz i ≤ res.2 ∧ res.1 i % al i = 0) ∧
      (∀ i j, i ≠ j → DisjointRange (res.1 i) (sz i) (res.1 j) (sz j))
  | 0, _, _, _ => by
    refine ⟨le_rfl, by simp [placeSeq], fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, sz, al, hal => by
    have ih := placeSeq_spec (alignUp base (al 0) + sz 0) n
      (fun i => sz i.succ) (fun i => al i.succ) (fun i => hal i.succ)
    rcases ih with ⟨hge, hle, hbounds, hdisj⟩
    have ha0_ge : base ≤ alignUp base (al 0) := alignUp_ge base (al 0)
    have ha0_le : alignUp base (al 0) ≤ base + al 0 := alignUp_le base (al 0) (hal 0)
    have ha0_mod : alignUp base (al 0) % al 0 = 0 := alignUp_dvd base (al 0) (hal 0)
    simp only [placeSeq]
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
          exact Or.inr (Or.inr (Or.inl (by omega)))
      | succ k =>
        induction j using Fin.cases with
        | zero =>
          simp only [Fin.cases_zero, Fin.cases_succ]
          have hk := hbounds k
          exact Or.inr (Or.inr (Or.inr (by omega)))
        | succ m =>
          simp only [Fin.cases_succ]
          have hkm : k ≠ m := fun h => hij (by rw [h])
          exact hdisj k m hkm

/-- Constructive non-vacuity lemma: every `AbiLayout` satisfying `aligns_valid` and
    `footprint_fits` admits at least one concrete `X86MemLayout` satisfying `AdmissibleLayout`. -/
theorem exists_admissible_layout {In Out : Type}
    (prog : X86Program) (abi : AbiLayout In Out) :
    ∃ L : X86MemLayout abi.numInputs abi.numOutputs,
      AdmissibleLayout prog abi.paramCount abi.inSizes abi.inAligns
        abi.outSizes abi.outAligns abi.scratchBytes abi.coinBytes abi.allowedAliases L := by
  set b0 := 4096 -- imageBase (4096-aligned)
  set b1 := alignUp (b0 + prog.totalSize) 8 -- paramsAddr
  set b2 := alignUp (b1 + abi.paramCount * 8) 8 -- inViewsDescAddr
  set b3 := alignUp (b2 + abi.numInputs * 16) 8 -- outViewsDescAddr
  set b4 := alignUp (b3 + abi.numOutputs * 16) 16 -- scratchAddr
  set b5 := alignUp (b4 + abi.scratchBytes) 8 -- coinsAddr
  set b6 := alignUp (b5 + abi.coinBytes) 4 -- statusAddr
  set b7 := alignUp (b6 + 4) 16 -- stackBase
  set b8 := b7 + stackReserveBytes
  set inPlaced := placeSeq b8 abi.numInputs abi.inSizes abi.inAligns
  set b9 := inPlaced.2
  set outPlaced := placeSeq b9 abi.numOutputs abi.outSizes abi.outAligns
  set b10 := outPlaced.2
  have hInPos : ∀ i, 0 < abi.inAligns i := fun i => by have := (abi.aligns_valid.1 i).1; omega
  have hOutPos : ∀ j, 0 < abi.outAligns j := fun j => by have := (abi.aligns_valid.2 j).1; omega
  have hInSpec := placeSeq_spec b8 abi.numInputs abi.inSizes abi.inAligns hInPos
  have hOutSpec := placeSeq_spec b9 abi.numOutputs abi.outSizes abi.outAligns hOutPos
  change b8 ≤ b9 ∧ b9 ≤ b8 + ∑ i, (abi.inSizes i + abi.inAligns i) ∧
    (∀ i, b8 ≤ inPlaced.1 i ∧ inPlaced.1 i + abi.inSizes i ≤ b9 ∧ inPlaced.1 i % abi.inAligns i = 0) ∧
    (∀ i j, i ≠ j → DisjointRange (inPlaced.1 i) (abi.inSizes i) (inPlaced.1 j) (abi.inSizes j)) at hInSpec
  change b9 ≤ b10 ∧ b10 ≤ b9 + ∑ j, (abi.outSizes j + abi.outAligns j) ∧
    (∀ j, b9 ≤ outPlaced.1 j ∧ outPlaced.1 j + abi.outSizes j ≤ b10 ∧ outPlaced.1 j % abi.outAligns j = 0) ∧
    (∀ i j, i ≠ j → DisjointRange (outPlaced.1 i) (abi.outSizes i) (outPlaced.1 j) (abi.outSizes j)) at hOutSpec
  have h1_ge : b0 + prog.totalSize ≤ b1 := alignUp_ge _ 8
  have h1_le : b1 ≤ b0 + prog.totalSize + 8 := alignUp_le _ 8 (by decide)
  have h2_ge : b1 + abi.paramCount * 8 ≤ b2 := alignUp_ge _ 8
  have h2_le : b2 ≤ b1 + abi.paramCount * 8 + 8 := alignUp_le _ 8 (by decide)
  have h3_ge : b2 + abi.numInputs * 16 ≤ b3 := alignUp_ge _ 8
  have h3_le : b3 ≤ b2 + abi.numInputs * 16 + 8 := alignUp_le _ 8 (by decide)
  have h4_ge : b3 + abi.numOutputs * 16 ≤ b4 := alignUp_ge _ 16
  have h4_le : b4 ≤ b3 + abi.numOutputs * 16 + 16 := alignUp_le _ 16 (by decide)
  have h5_ge : b4 + abi.scratchBytes ≤ b5 := alignUp_ge _ 8
  have h5_le : b5 ≤ b4 + abi.scratchBytes + 8 := alignUp_le _ 8 (by decide)
  have h6_ge : b5 + abi.coinBytes ≤ b6 := alignUp_ge _ 4
  have h6_le : b6 ≤ b5 + abi.coinBytes + 4 := alignUp_le _ 4 (by decide)
  have h7_ge : b6 + 4 ≤ b7 := alignUp_ge _ 16
  have h7_le : b7 ≤ b6 + 4 + 16 := alignUp_le _ 16 (by decide)
  have hB8LeB9 : b8 ≤ b9 := hInSpec.1
  have hB9LeB10 : b9 ≤ b10 := hOutSpec.1
  have hTotalMax : b10 < 2 ^ 47 := by
    have hfp := abi.footprint_fits
    have hprog := prog.hTotalBound
    have hInEnd : b9 ≤ b8 + ∑ i, (abi.inSizes i + abi.inAligns i) := hInSpec.2.1
    have hOutEnd : b10 ≤ b9 + ∑ j, (abi.outSizes j + abi.outAligns j) := hOutSpec.2.1
    have hMax : maxImageBytes = 64 * 1024 * 1024 := rfl
    have hStack : stackReserveBytes = 1024 * 1024 := rfl
    have hMul : (abi.numInputs + abi.numOutputs) * 16 = abi.numInputs * 16 + abi.numOutputs * 16 :=
      Nat.add_mul _ _ _
    omega
  refine ⟨{
    imageBase := b0, paramsAddr := b1, inViewsDescAddr := b2, outViewsDescAddr := b3,
    inAddrs := inPlaced.1, outAddrs := outPlaced.1, scratchAddr := b4, coinsAddr := b5,
    statusAddr := b6, stackBase := b7
  }, ?_⟩
  refine {
    image_lo := le_rfl
    image_hi := by dsimp; omega
    image_align := by dsimp [b0]
    params_lo := by dsimp; omega
    params_hi := by dsimp; omega
    params_align := alignUp_dvd _ 8 (by decide)
    inDesc_lo := by dsimp; omega
    inDesc_hi := by dsimp; omega
    inDesc_align := alignUp_dvd _ 8 (by decide)
    outDesc_lo := by dsimp; omega
    outDesc_hi := by dsimp; omega
    outDesc_align := alignUp_dvd _ 8 (by decide)
    in_bounds := fun i => by
      have hi := hInSpec.2.2.1 i
      exact ⟨by dsimp; omega, by dsimp; omega, hi.2.2⟩
    out_bounds := fun j => by
      have hj := hOutSpec.2.2.1 j
      exact ⟨by dsimp; omega, by dsimp; omega, hj.2.2⟩
    scratch_lo := by dsimp; omega
    scratch_hi := by dsimp; omega
    scratch_align := alignUp_dvd _ 16 (by decide)
    coins_lo := Or.inr (by dsimp; omega)
    coins_hi := by dsimp; omega
    coins_align := alignUp_dvd _ 8 (by decide)
    status_lo := by dsimp; omega
    status_hi := by dsimp; omega
    status_align := alignUp_dvd _ 4 (by decide)
    stack_lo := by dsimp; omega
    stack_hi := by dsimp; omega
    stack_align := alignUp_dvd _ 16 (by decide)
    sys_disjoint := by
      refine ⟨?_, ?_, ?_⟩
      · intro a b ha hb hne
        have ha8 : a < 8 := ha
        have hb8 : b < 8 := hb
        interval_cases a <;> interval_cases b <;>
          first
          | exact absurd rfl hne
          | exact Or.inr (Or.inr (Or.inl (by simp; omega)))
          | exact Or.inr (Or.inr (Or.inr (by simp; omega)))
      · intro i r hr
        have hi := hInSpec.2.2.1 i
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact Or.inr (Or.inr (Or.inr (by dsimp; omega)))
      · intro j r hr
        have hj := hOutSpec.2.2.1 j
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact Or.inr (Or.inr (Or.inr (by dsimp; omega)))
    out_disjoint := hOutSpec.2.2.2
    in_out_alias := fun i j => by
      have hi := hInSpec.2.2.1 i
      have hj := hOutSpec.2.2.1 j
      exact Or.inl (Or.inr (Or.inr (Or.inl (by dsimp; omega))))
  }

/-- Permission predicate for every byte address in an admissible layout. -/
def isWritableAddr {numIn numOut : ℕ}
    (outSizes : Fin numOut → ℕ) (scratchBytes : ℕ)
    (L : X86MemLayout numIn numOut) (a : ℕ) : Prop :=
  (∃ j : Fin numOut, inRange a (L.outAddrs j) (outSizes j)) ∨
  inRange a L.scratchAddr scratchBytes ∨
  inRange a L.statusAddr 4 ∨
  inRange a L.stackBase stackReserveBytes

def isExecAddr {numIn numOut : ℕ} (prog : X86Program)
    (L : X86MemLayout numIn numOut) (a : ℕ) : Prop :=
  inRange a (L.imageBase + prog.textOffset) prog.text.size

def isReadableAddr {numIn numOut : ℕ} (prog : X86Program)
    (paramCount : ℕ) (inSizes : Fin numIn → ℕ) (outSizes : Fin numOut → ℕ)
    (scratchBytes coinBytes : ℕ) (L : X86MemLayout numIn numOut) (a : ℕ) : Prop :=
  isWritableAddr outSizes scratchBytes L a ∨
  isExecAddr prog L a ∨
  inRange a (L.imageBase + prog.rodataOffset) prog.rodata.size ∨
  inRange a L.paramsAddr (paramCount * 8) ∨
  inRange a L.inViewsDescAddr (numIn * 16) ∨
  inRange a L.outViewsDescAddr (numOut * 16) ∨
  inRange a L.coinsAddr coinBytes ∨
  (∃ i : Fin numIn, inRange a (L.inAddrs i) (inSizes i))

end SigabaNeo.Hardware.X86
