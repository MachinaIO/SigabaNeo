import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-! # PTX ABI v1
A six-pointer launch passes scalar parameters, input and output descriptors, scratch,
random bytes and a status word. Adapted from SigabaNeoHardware at 94d88e0c.
-/

namespace SigabaNeo.Hardware

/-- The complete bytes passed to the driver and the entry in that module. -/
structure Artifact where
  symbol : String
  payload : ByteArray
  deriving DecidableEq

/-- Dimensions and dynamic shared memory in bytes. -/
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


/-- Allocation sizes and alignments in bytes. The footprint includes conservative padding. -/
structure AbiLayout where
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
  aligns_valid   : (∀ i, 8 ≤ inAligns i ∧ inAligns i ≤ 4096 ∧ (∃ k : ℕ, inAligns i = 2 ^ k)) ∧
                   (∀ j, 8 ≤ outAligns j ∧ outAligns j ≤ 4096 ∧ (∃ k : ℕ, outAligns j = 2 ^ k))
  aliases_compat : ∀ pair ∈ allowedAliases,
                     inSizes pair.1 = outSizes pair.2 ∧ inAligns pair.1 = outAligns pair.2
  footprint_fits :
    (∑ i, (inSizes i + inAligns i)) + (∑ j, (outSizes j + outAligns j)) +
    (numInputs + numOutputs) * 16 + paramCount * 8 + scratchBytes + coinBytes +
    (68 * 1024 * 1024) < 2 ^ 47

/-- A successful run determines every output byte, including any algorithmic abort flag. -/
structure RelationalSemantics (Prog : Type) where
  decode     : Artifact → Option Prog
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


/-- A checked little-endian load shared by all word-array kernels. -/
def readU64LE (b : ByteArray) (off : ℕ) : Option UInt64 :=
  if h : off + 8 ≤ b.data.size then
    let b0 := (b.data[off]'(by omega)).toUInt64
    let b1 := (b.data[off + 1]'(by omega)).toUInt64
    let b2 := (b.data[off + 2]'(by omega)).toUInt64
    let b3 := (b.data[off + 3]'(by omega)).toUInt64
    let b4 := (b.data[off + 4]'(by omega)).toUInt64
    let b5 := (b.data[off + 5]'(by omega)).toUInt64
    let b6 := (b.data[off + 6]'(by omega)).toUInt64
    let b7 := (b.data[off + 7]'(by omega)).toUInt64
    some (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
          (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56))
  else none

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


end SigabaNeo.Hardware
