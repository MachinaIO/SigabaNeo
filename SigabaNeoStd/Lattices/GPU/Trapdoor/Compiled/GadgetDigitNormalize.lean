import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDigitEncode

/-!
# The leading-word selection and funnel shifts of the digit conversion

After whole-word shifts, the most significant nonzero word is on top.
Its leading-zero count finishes the normalization. The resulting 128-bit
integer is the significand in the upper half and zeros in the lower half.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitConvert
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Lachesis.Float

set_option exponentiation.threshold 2048

variable {n d x y z o : ℕ}

/-- The register window after shifts by whole words. The original input
has at most 71 bits, so the lowest word in the window is zero. -/
structure Window (n d x y z o : ℕ) : Prop where
  hi : 0 < x ∧ x < 2^32
  mid : y < 2^32
  lo : z < 2^32
  offset : o = 32 ∨ o = 64 ∨ o = 96
  packed : n * 2^d * 2^o = x * 2^96 + y * 2^64 + z * 2^32

theorem Window.equal (h : Window n d x y z o) (c : ℕ) :
    n * 2^d * 2^(o+c) =
      x * 2^c * 2^96 + y * 2^c * 2^64 + z * 2^c * 2^32 := by
  rw [Nat.pow_add,← Nat.mul_assoc,h.packed]
  ring

theorem Window.count_eq (h : Window n d x y z o) (hn : 0 < n) (small : n < 2^41)
    (hd : d ≤ 30) : o + LiftConvert.shift x = count n d := by
  have b := bits hn small
  have a := (Nat.log2_lt h.hi.1.ne').mpr h.hi.2
  have order' : (n * 2^d * 2^o).log2 = x.log2 + 96 := by
    have upper := Nat.lt_log2_self (n := x)
    have lower := Nat.log2_self_le h.hi.1.ne'
    have m := h.mid
    have l := h.lo
    apply (Nat.log2_eq_iff (by positivity : n*2^d*2^o ≠ 0)).mpr
    rw [h.packed,Nat.pow_add,show x.log2+96+1 = x.log2+1+96 by omega,Nat.pow_add]
    omega
  rw [order (by positivity : 0 < n*2^d) o,order hn d] at order'
  unfold count LiftConvert.shift
  omega

theorem Window.align (h : Window n d x y z o) (hn : 0 < n)
    (small : n < 2^41) (hd : d ≤ 30) :
    x * 2^LiftConvert.shift x * 2^96 + y * 2^LiftConvert.shift x * 2^64 + z * 2^LiftConvert.shift x * 2^32 =
      significand n * 2^64 := by
  rw [← h.equal,h.count_eq hn small hd,normalized hn small hd]

theorem Window.mod_count (h : Window n d x y z o) :
    (o+LiftConvert.shift x)%32 = LiftConvert.shift x := by
  have := h.offset
  unfold LiftConvert.shift
  omega

theorem funnel (hx : x < 2^32) (hy : y < 2^32) {c k : ℕ} (eq : k%32 = c) :
    (AluOp.shf false false).apply [y,x,k] =
      (y * 2^c + x * 2^c * 2^32) / 2^32 % 2^32 := by
  change (y % 2^32 + 2^32 * (x % 2^32)) * 2^(k%32) / 2^32 % 2^32 = _
  rw [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,eq]
  congr 3
  ring

private theorem gap (y x : ℕ) :
    (y * 2^LiftConvert.shift x) % 2^32 + 2^LiftConvert.shift x ≤ 2^32 := by
  have h : LiftConvert.shift x ≤ 32 := by unfold LiftConvert.shift; omega
  have split : 2^32 = 2^(32-LiftConvert.shift x) * (2:ℕ)^LiftConvert.shift x := by
    rw [← Nat.pow_add,Nat.sub_add_cancel h]
  rw [split,Nat.mul_mod_mul_right,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (Nat.mod_lt y (by positivity : 0 < 2^(32-LiftConvert.shift x)))

theorem Window.shifts (h : Window n d x y z o) (hn : 0 < n)
    (small : n < 2^41) (hd : d ≤ 30) :
    let step := fun a b => (AluOp.shf false false).apply [b,a,o+LiftConvert.shift x]
    step x y = significand n / 2^32 ∧ step y z = significand n % 2^32 ∧
      step z 0 = 0 ∧ step 0 0 = 0 := by
  dsimp only
  rw [funnel h.hi.2 h.mid h.mod_count,funnel h.mid h.lo h.mod_count,
    funnel h.lo (by decide) h.mod_count,LiftConvert.funnel_zero]
  have eq := h.align hn small hd
  have sig := significand_range hn small
  have b := Nat.mul_lt_mul_of_pos_right h.lo (by positivity : 0 < (2:ℕ)^LiftConvert.shift x)
  have g := gap y x
  rw [Nat.zero_mul,Nat.zero_add,Nat.mul_div_cancel _ (by decide : 0 < (2:ℕ)^32)]
  generalize x * 2^LiftConvert.shift x = X at *
  generalize y * 2^LiftConvert.shift x = Y at *
  generalize z * 2^LiftConvert.shift x = Z at *
  generalize significand n = S at *
  have high : (Y + X * 2^32) / 2^32 = S / 2^32 := by omega
  have low : (Z + Y * 2^32) / 2^32 + X * 2^32 = S := by omega
  have missing : Z % 2^32 = 0 := by omega
  rw [high,Nat.mod_eq_of_lt (show S / 2^32 < 2^32 by omega),missing]
  refine ⟨rfl,?_,rfl,rfl⟩
  rw [← low,Nat.add_mul_mod_self_right]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitConvert
