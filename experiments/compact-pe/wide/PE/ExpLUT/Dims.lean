import PE.ExpLUT.Laws
import PE.ExpLUT.KeyGen
import PE.ExpLUT.NegacyclicNorm

/-!
# The dimensions of the ExpLUT instance at each index

The implementation circuit, the correctness bound and the security reduction all use these
dimensions. Every quantity is a function of the number of states `S` of the programs (the problem's
width) and of the index `κ` (the number of attribute bytes), and is written so that the circuit can
state it as a size expression (`+`, `*`, `⌈log₂ ·⌉`, `2^·` and constants).

* `addr S = ⌈log₂ 256 S⌉`: the address bits of a table entry, `W = 2^addr` (the lookup width,
  `Growing.tableAddress`);
* `unit S κ = (addr S + 16) (κ + 1)`: the unit of all bit lengths below;
* `volume S κ = unit S κ · (addr S + 16 + 4 ⌈log₂ (κ + 1)⌉)`, the growth budget;
* `ringExp S κ = addr S + 1 + 2 ⌈log₂ (κ + 1)⌉ + ⌈log₂ (⌈log₂ (κ + 1)⌉ + 1)⌉`: the ring degree `N = 2^ringExp`;
* `modBits S κ = 8 volume`: `q = 2^K − 1`, `τ = K`;
* `mbar S κ = 3 N K + 408 unit`: the columns of `Ā`;
* `floodBits = 16 unit`, `shiftBits = 3 volume`, `boxBits = 4 volume`: the flooding width, the
  shifts covered by the key boxes and the coefficients of the big key box, as powers of two.

The ring is `ℤ_{2^K − 1}[X]/(X^N + 1)` (`Rg`), with the canonical subgroup `H` of order `W` and the
binary gadget (`setting`).
-/

namespace AdvancedCryptography.ExpLUT.Dim

open SigabaNeo.Lattices Matrix Cslib

/-! ### The dimensions as numbers -/

/-- `⌈log₂ 256 S⌉`. -/
def addr (S : ℕ) : ℕ := Nat.clog 2 (S * 256)

/-- The unit of the bit lengths: `(addr S + 16) (κ + 1)`. -/
def unit (S κ : ℕ) : ℕ := (addr S + 16) * (κ + 1)

/-- The logarithmic bound on exponents in one layer. -/
def logUnit (S κ : ℕ) : ℕ := addr S + 16 + 4 * Nat.clog 2 (κ + 1)

/-- Reserve one logarithmic growth bound for each unit of the evaluation. -/
def volume (S κ : ℕ) : ℕ := unit S κ * logUnit S κ

/-- `log₂ N`. -/
def ringExp (S κ : ℕ) : ℕ := addr S + 1 + 2 * Nat.clog 2 (κ + 1) + Nat.clog 2 (Nat.clog 2 (κ + 1) + 1)

/-- `K`, with `q = 2^K − 1`. -/
def modBits (S κ : ℕ) : ℕ := 8 * volume S κ

/-- `m̄`. -/
def mbar (S κ : ℕ) : ℕ := 3 * (2 ^ ringExp S κ * modBits S κ) + 408 * unit S κ

/-- `log₂` of the flooding width. -/
def floodBits (S κ : ℕ) : ℕ := 16 * unit S κ

/-- `log₂` of the bound on the shifts covered by the key boxes. -/
def shiftBits (S κ : ℕ) : ℕ := 3 * volume S κ

/-- `log₂` of the bound on the coefficients of the big key box. -/
def boxBits (S κ : ℕ) : ℕ := 4 * volume S κ

theorem addr_add_le_unit (S κ : ℕ) : addr S + 16 ≤ unit S κ :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem addr_le_unit (S κ : ℕ) : addr S ≤ unit S κ := by
  have := addr_add_le_unit S κ; omega

theorem sixteen_le_unit (S κ : ℕ) : 16 ≤ unit S κ := by
  have := addr_add_le_unit S κ; omega

theorem unit_le_volume (S κ : ℕ) : unit S κ ≤ volume S κ :=
  Nat.le_mul_of_pos_right _ (by unfold logUnit; omega)

theorem sixteen_le_volume (S κ : ℕ) : 16 ≤ volume S κ :=
  (sixteen_le_unit S κ).trans (unit_le_volume S κ)

theorem unit_le_modBits (S κ : ℕ) : unit S κ ≤ modBits S κ := by
  have := unit_le_volume S κ
  unfold modBits; omega

theorem two_le_modBits (S κ : ℕ) : 2 ≤ modBits S κ := by
  have := sixteen_le_unit S κ; have := unit_le_modBits S κ; omega

theorem addr_le_modBits (S κ : ℕ) : addr S ≤ modBits S κ :=
  (addr_le_unit S κ).trans (unit_le_modBits S κ)

theorem addr_lt_ringExp (S κ : ℕ) : addr S < ringExp S κ := by
  unfold ringExp; omega

/-! ### The dimensions as a structure -/

/-- The dimensions of an instance: `N = 2^e`, `q = 2^K − 1`, `W = 2^b`, `m̄ = mb`. -/
structure Dims where
  /-- `N = 2^e`. -/
  e : ℕ
  /-- `q = 2^K − 1`, `τ = K`. -/
  K : ℕ
  /-- `W = 2^b`. -/
  b : ℕ
  /-- `m̄`: the columns of `Ā`. -/
  mb : ℕ
  hK : 2 ≤ K
  hb : b ≤ K
  /-- `2W ∣ N` (the canonical `H`). -/
  h2 : 2 * 2 ^ b ∣ 2 ^ e
  hlt : 2 ^ b < 2 ^ e

/-- The dimensions for `S` states at the index `κ`. -/
def dims (S κ : ℕ) : Dims where
  e := ringExp S κ
  K := modBits S κ
  b := addr S
  mb := mbar S κ
  hK := two_le_modBits S κ
  hb := addr_le_modBits S κ
  h2 := by
    rw [show 2 * 2 ^ addr S = 2 ^ (addr S + 1) by rw [pow_succ, Nat.mul_comm]]
    exact pow_dvd_pow 2 (by unfold ringExp; omega)
  hlt := Nat.pow_lt_pow_right (by decide) (addr_lt_ringExp S κ)

variable (D : Dims)

/-- `N`. -/
abbrev Dims.N : ℕ := 2 ^ D.e

/-- The modulus `2^K − 1`. -/
abbrev Dims.q : ℕ := 2 ^ D.K - 1

/-- The lookup width `W = 2^b`. -/
abbrev Dims.W : ℕ := 2 ^ D.b

theorem Dims.one_lt_q : 1 < D.q := by
  have : 4 ≤ 2 ^ D.K := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ D.K := Nat.pow_le_pow_right (by norm_num) D.hK
  simp only [Dims.q]; omega

instance : NeZero D.q := ⟨by have := D.one_lt_q; omega⟩

theorem Dims.K_pos : 0 < D.K := by have := D.hK; omega

theorem Dims.N_pos : 0 < D.N := by positivity

theorem Dims.W_dvd : 2 ^ D.b ∣ D.N := (Dvd.intro_left 2 rfl).trans D.h2

theorem Dims.q_le : D.q ≤ 2 ^ D.K := Nat.sub_le _ _

/-! ### The ring and the setting -/

/-- The ring `ℤ_{2^K − 1}[X]/(X^N + 1)`. -/
abbrev Rg := Negacyclic (ZMod D.q) D.N

/-- The ring with automorphisms. -/
noncomputable def expRing : ExpRing (Rg D) :=
  expRingMersenne D.K D.N D.b D.hb D.N_pos D.W_dvd D.hlt

/-- **The setting**: canonical `H`, binary digits, `τ = K`. -/
noncomputable def setting : Setting (Rg D) :=
  canonSetting (expRing D) rfl D.h2 (binaryDigits D.N D.q D.K D.q_le) (binaryDigits_g D.q_le)

@[simp] theorem setting_digitBound : (setting D).digitBound = 1 := rfl
@[simp] theorem setting_τ : (setting D).τ = D.K := rfl
@[simp] theorem setting_b : (setting D).b = D.b := rfl
@[simp] theorem setting_W : (setting D).E.W = 2 ^ D.b := rfl
@[simp] theorem setting_n : (setting D).E.n = D.N := rfl

/-- The columns of `Ā`. -/
abbrev Wb := Fin D.mb

/-- The helpers: `(t, 0)` is `g_t`, `(t, 1)` is `g_t⁻¹`. -/
abbrev Jh := Fin D.b × Fin 2

/-- The exponents of the helpers. -/
def je (k : Jh D) : ℕ := if k.2 = 0 then 2 ^ (k.1 : ℕ) else 2 ^ D.b - 2 ^ (k.1 : ℕ)

/-- **The helper map**. -/
def helperMap : HelperMap (setting D) (Jh D) where
  je := je D
  fwd t := (t, 0)
  inv t := (t, 1)
  je_fwd t := by simp [je]
  je_inv t := by simp [je]

/-- `⌊q/2⌉ = 2^{K − 1}`. -/
noncomputable def half : Rg D := algebraMap (ZMod D.q) (Rg D) (2 ^ (D.K - 1))

/-- The message bit as a ring element. -/
noncomputable def msgR (μ : Bool) : Rg D := if μ then 1 else 0

/-! ### The scheme's objects at `κ` attribute positions -/

/-- The attribute positions: one byte per position. -/
abbrev Pos (κ : ℕ) := Fin κ

abbrev MPKt (κ : ℕ) := MPK (setting D) (Wb D) (Jh D) (Pos κ)
abbrev MSKt (κ : ℕ) := MSK (setting D) (Wb D) (Jh D) (Pos κ)
abbrev CTt (κ : ℕ) := Ciphertext (setting D) (Wb D) (Jh D) (Pos κ)
abbrev KColt := KCol (Wb D) (Jh D) D.K (2 ^ D.b)
abbrev Keyt := KColt D → Rg D

end AdvancedCryptography.ExpLUT.Dim
