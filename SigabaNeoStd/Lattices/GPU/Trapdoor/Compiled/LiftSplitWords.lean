import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitSlot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.LiftKernel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Lift

/-!
# Addresses and words of a split proposal coordinate

Coordinate `i` of polynomial `i/1024` occupies two consecutive rows of
the workspace. The compiler forms the row with a bit-field insertion and
reaches the high part by setting bit ten. It takes the arithmetic shift
`x >> scale` as a logical shift followed by a truncation to 32 bits.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lift.Grid.Split
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery Lifting

/-- The loaded 64-bit word of a signed coordinate. -/
abbrev raw (x : ℤ) : ℕ := (x % 2^64).toNat

theorem raw_cast (x : ℤ) : (raw x : ℤ) = x % 2^64 :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by norm_num))

theorem raw_lt (x : ℤ) : raw x < 2^64 := by
  have := raw_cast x
  have := Int.emod_lt_of_pos x (by norm_num : (0:ℤ) < 2^64)
  omega

/-- The 32-bit mask keeps the low part. -/
theorem lowWord (b : ℕ) (x : ℤ) :
    low32 (low32 (u (raw x)) &&& u (2^Decision.shift b-1)) = u (low b x) := by
  have hs := Decision.shift_le b
  have hp : 2^Decision.shift b ≤ 2^30 := Nat.pow_le_pow_right (by decide) hs
  have pos : 0 < 2^Decision.shift b := Nat.two_pow_pos _
  have dvd : 2^Decision.shift b ∣ 2^32 := Nat.pow_dvd_pow 2 (by omega)
  have value : low b x = raw x % 2^Decision.shift b := by
    have cast : ((2:ℤ)^Decision.shift b) = ((2^Decision.shift b : ℕ) : ℤ) := by push_cast; rfl
    unfold low u32
    rw [← raw_cast,cast,← Int.natCast_mod]
    have := Nat.mod_lt (raw x) pos
    omega
  rw [value,low32,low32,UInt64.toNat_and,toNat_ofNat_lt (raw_lt x),
    toNat_ofNat_lt (lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)),
    toNat_ofNat_lt (by omega),Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ dvd,
    Nat.mod_eq_of_lt (by have := Nat.mod_lt (raw x) pos; omega)]

/-- A logical shift and a truncation give the low word of `x >> scale`. -/
theorem highWord (b : ℕ) (x : ℤ) :
    low32 (shrw 64 (u (raw x)) (u (Decision.shift b))) = u (u32 (high b x)) := by
  have hs := Decision.shift_le b
  have pos : 0 < 2^Decision.shift b := Nat.two_pow_pos _
  have cast : ((2:ℤ)^Decision.shift b) = ((2^Decision.shift b : ℕ) : ℤ) := by push_cast; rfl
  have whole : (2:ℤ)^64 = 2^Decision.shift b*(2^(32-Decision.shift b)*2^32) := by
    rw [← pow_add,← pow_add]
    congr 1
    omega
  have value : u32 (high b x) = raw x / 2^Decision.shift b % 2^32 := by
    have split := Int.mul_ediv_add_emod x (2^64)
    have hx : x = raw x+2^Decision.shift b*(2^32*(2^(32-Decision.shift b)*(x/2^64))) := by
      rw [raw_cast]
      linear_combination (-1 : ℤ)*split+(x/2^64)*whole
    have e : x/2^Decision.shift b =
        raw x/2^Decision.shift b+2^32*(2^(32-Decision.shift b)*(x/2^64)) := by
      conv_lhs => rw [hx]
      exact Int.add_mul_ediv_left _ _ (by positivity)
    unfold high u32
    rw [e,Int.add_mul_emod_self_left,cast,← Int.natCast_ediv]
    omega
  have m : (Decision.shift b).min 64 = Decision.shift b := Nat.min_eq_left (by omega)
  rw [value,shrw,toNat_ofNat_lt (raw_lt x),toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (raw_lt x),Nat.mod_eq_of_lt (by omega),m,
    Nat.shiftRight_eq_div_pow,low32,
    toNat_ofNat_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (raw_lt x))]

/-- The stored high part for either prime. -/
theorem reduced (b : ℕ) (x : ℤ) {p : ℕ} (hp : p < 2^32) :
    (reduceWord (low32 (shrw 64 (u (raw x)) (u (Decision.shift b)))) p).toNat =
      residue (word (high b x)) p := by
  rw [highWord,Lift.reduced _ hp]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lift.Grid.Split
