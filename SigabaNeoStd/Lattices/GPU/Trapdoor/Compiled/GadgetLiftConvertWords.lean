import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetLiftConvertCode

/-!
# The lift conversion of gadget_kernel: register words

The conversion at instructions 37 to 133 receives a word `v` below `2^31`. Its negation
has the magnitude `v` in the lowest of four 32-bit words, so the normalisation shifts by
`96 + shift v` and the 64 leading bits are `lead v * 2^32`. Their conversion to binary64
is exact, and the kernel subtracts `32 + shift v` from the exponent and sets the sign.
This file names these words, evaluates each instruction on them and shows that the final
word `word v` reads `v` with a negative sign, or zero.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.LiftConvert
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec Lachesis.Float
open SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst (convertOp convertOp_of)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

variable {v x y c m : ℕ}

/-! ## The words -/

/-- Number of leading zeros of a nonzero 32-bit word. -/
def shift (v : ℕ) : ℕ := 31 - v.log2

/-- The word shifted so that its leading bit is bit 31. -/
def lead (v : ℕ) : ℕ := v * 2^shift v

/-- The binary64 word of a positive `v` below `2^32`. -/
def magnitude (v : ℕ) : ℕ := (1053 - shift v) * 2^52 + lead v * 2^21

/-- The binary64 word that instruction 133 leaves in register 114: zero, or `v` with the
sign bit. -/
def word (v : ℕ) : ℕ := if v = 0 then 0 else 2^63 + magnitude v

theorem shift_lt (v : ℕ) : shift v < 32 := by
  unfold shift
  omega

theorem lead_bounds (hv : 0 < v) (hl : v < 2^32) : 2^31 ≤ lead v ∧ lead v < 2^32 := by
  have ne : v ≠ 0 := by omega
  have a : v.log2 < 32 := (Nat.log2_lt ne).mpr hl
  have lo := Nat.log2_self_le ne
  have hi := Nat.lt_log2_self (n := v)
  have e : 2^v.log2 * 2^(31 - v.log2) = 2^31 := by
    rw [← Nat.pow_add,show v.log2 + (31 - v.log2) = 31 by omega]
  have f : 2^(v.log2 + 1) * 2^(31 - v.log2) = 2^32 := by
    rw [← Nat.pow_add,show v.log2 + 1 + (31 - v.log2) = 32 by omega]
  have p : 0 < 2^(31 - v.log2) := by positivity
  unfold lead shift
  constructor
  · rw [← e]
    exact Nat.mul_le_mul_right _ lo
  · rw [← f]
    exact Nat.mul_lt_mul_of_pos_right hi p

theorem magnitude_lt (hv : 0 < v) (hl : v < 2^32) : magnitude v < 2^63 := by
  have := lead_bounds hv hl
  unfold magnitude
  omega

theorem word_lt (hl : v < 2^32) : word v < 2^64 := by
  unfold word
  split
  · decide
  · have := magnitude_lt (by omega) hl
    omega

theorem word_zero : word 0 = 0 := rfl

theorem word_pos (hv : 0 < v) : word v = 2^63 + magnitude v := by
  rw [word,ite_eq_right (by omega)]

/-! ## The leading bit -/

theorem msb_eq : ∀ (w : ℕ) {x : ℕ}, 0 < x → x < 2^w → msb? w x = some x.log2
  | 0, x, hx, hl => by omega
  | w+1, x, hx, hl => by
    unfold msb?
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.find?_cons]
    cases e : x.testBit w with
    | true =>
      have ge := Nat.ge_two_pow_of_testBit e
      rw [(Nat.log2_eq_iff (by omega)).mpr ⟨ge,hl⟩]
    | false =>
      have small : x < 2^w := by
        rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at e
        have q : x / 2^w < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
          rw [Nat.pow_succ,Nat.mul_comm] at hl
          exact hl)
        refine (Nat.div_eq_zero_iff_lt (by positivity)).mp ?_
        generalize x / 2^w = d at e q
        omega
      exact msb_eq w hx small

/-- Instruction 101 on a nonzero word. -/
theorem clz_eq (hv : 0 < v) (hl : v < 2^32) : (AluOp.clz 32).apply [v] = shift v := by
  change ((msb? 32 v).map (32 - 1 - ·)).getD 32 = _
  rw [msb_eq 32 hv hl]
  rfl

/-! ## Integer instructions -/

theorem widen32 (_ : x < 2^32) : (AluOp.cvt 64 32 false).apply [x] = x := by
  change x % 2^32 % 2^64 = x
  omega

theorem low (_ : x < 2^64) : (AluOp.cvt 32 64 false).apply [x] = x % 2^32 := by
  change x % 2^64 % 2^32 = _
  omega

theorem widen64 (_ : x < 2^64) : (AluOp.cvt 128 64 false).apply [x] = x := by
  change x % 2^64 % 2^128 = x
  omega

theorem high (h : x < 2^64) : (AluOp.shr 64 false).apply [x,32] = x / 2^32 := by
  change (x % 2^64) >>> 32 = _
  rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt h]

theorem negate64 (h : 0 < x) (hl : x < 2^64) : (AluOp.sub 64).apply [0,x] = 2^64 - x := by
  change ofInt 64 (((0:ℕ):ℤ) - x) = _
  unfold ofInt
  omega

theorem borrow64 (h : 0 < x) (hl : x < 2^64) :
    (AluOp.setp .ge 64 false).apply [0,x] = 0 := by
  change (if Cmp.on .ge 64 false 0 x then 1 else 0) = 0
  simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,decide_eq_true_eq]
  split <;> omega

theorem sign (h : x < 2^31) : (AluOp.or 32).apply [2147483648,x] = 2^31 + x := by
  change (2^31 ||| x) % 2^32 = _
  have e := Nat.two_pow_add_eq_or_of_lt h 1
  rw [Nat.mul_one] at e
  rw [← e]
  omega

theorem mask (_ : x < 2^64) : (AluOp.and 64).apply [x,4294967295] = x % 2^32 := by
  change (x &&& (2^32 - 1)) % 2^64 = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- A 64-bit insertion of a 32-bit high word above a 32-bit low word. -/
theorem join (hx : x < 2^32) (hy : y < 2^32) :
    (AluOp.bfi 64).apply [x,y,32,32] = x * 2^32 + y := by
  have e := bfi64_ok (u x) (u y) (u 32) (u 32)
  rw [toNat_ofNat_lt (show x < 2^64 by omega),toNat_ofNat_lt (show y < 2^64 by omega)] at e
  change (AluOp.bfi 64).apply [x,y,32,32] = _ at e
  rw [e]
  change (UInt64.ofNat (joinBits 32 (u x).toNat (u y).toNat % 2^64)).toNat = _
  rw [toNat_ofNat_lt (Nat.mod_lt _ (by decide)),toNat_ofNat_lt (show x < 2^64 by omega),
    toNat_ofNat_lt (show y < 2^64 by omega)]
  unfold joinBits
  omega

theorem join_defined : (AluOp.bfi 64).unspec [x,y,32,32] = none := rfl

/-- Instruction 103: the leading word moves to the top of its 32 bits. -/
theorem funnel (hl : v < 2^32) (hm : v * 2^c < 2^32) (hc : c < 32) :
    (AluOp.shf false false).apply [0,v,96+c] = v * 2^c := by
  change (0 % 2^32 + 2^32 * (v % 2^32)) * 2^((96+c) % 32) / 2^32 % 2^32 = _
  rw [show (96+c) % 32 = c by omega,Nat.mod_eq_of_lt hl,Nat.zero_mod,Nat.zero_add,
    Nat.mul_assoc,Nat.mul_div_cancel_left _ (by positivity),Nat.mod_eq_of_lt hm]

/-- Instructions 104 to 106: the lower words are zero. -/
theorem funnel_zero (k : ℕ) : (AluOp.shf false false).apply [0,0,k] = 0 := by
  change (0 % 2^32 + 2^32 * (0 % 2^32)) * 2^(k % 32) / 2^32 % 2^32 = _
  simp

theorem count (hc : c < 32) : (AluOp.add 32).apply [96,c] = 96 + c := by
  change (96 + c) % 2^32 = _
  omega

theorem nonzero (hc : c < 32) : (AluOp.setp .eq 32 true).apply [96+c,128] = 0 := by
  rw [alu_setp_eq_32]
  split <;> omega

theorem scaled (hc : c < 32) : (AluOp.shl 32).apply [96+c,20] = (96+c) * 2^20 := by
  change ((96+c) <<< 20) % 2^32 = _
  rw [Nat.shiftLeft_eq]
  omega

theorem offset (hc : c < 32) :
    (AluOp.sub 32).apply [67108864,(96+c) * 2^20] = 2^32 - (32+c) * 2^20 := by
  change ofInt 32 (((67108864:ℕ):ℤ) - ((96+c) * 2^20 : ℕ)) = _
  unfold ofInt
  omega

theorem adjust (hc : c < 32) (hx : (32+c) * 2^20 ≤ x) (hl : x < 2^32) :
    (AluOp.add 32).apply [2^32 - (32+c) * 2^20,x] = x - (32+c) * 2^20 := by
  change (2^32 - (32+c) * 2^20 + x) % 2^32 = _
  omega

/-! ## The two binary64 words -/

theorem rint_scale (neg : Bool) (n k : ℕ) : Mode.rn.rint neg n 1 (k:ℤ) = n * 2^k := by
  simp [Mode.rint,Nat.mod_one]

theorem rint_shift (neg : Bool) {n k : ℕ} (h : 2^k ∣ n) :
    Mode.rn.rint neg n 1 (-(k:ℤ)) = n / 2^k := by
  simp [Mode.rint,Nat.mod_eq_zero_of_dvd h]

/-- The nearest binary64 word of a positive integer whose rounded significand is `s`. -/
theorem round_word (neg : Bool) {n a s : ℕ} (hn : 0 < n) (ha : n.log2 = a) (hb : a < 1023)
    (hs : Mode.rn.rint neg n 1 ((0:ℤ) - a + 52) = s) (hr : s ≤ 2^53) :
    f64.round .rn false false (.num neg n 1 0) =
      some (f64.sign neg + ((a + 1022) * 2^52 + s)) := by
  have hm : f64.maxFin = 2047 * 2^52 - 1 := by decide +kernel
  have ne : n ≠ 0 := by omega
  have lo := Nat.log2_self_le ne
  rw [ha] at lo
  have mag : f64.mag .rn neg false n 1 0 = (a + 1022) * 2^52 + s := by
    simp only [Fmt.mag,Bool.false_eq_true,↓reduceIte,show f64.exponentBias = 1023 by decide,
      show f64.fracWidth = 52 by decide,Bool.false_and,ha,show (1:ℕ).log2 = 0 by decide,
      Nat.pow_zero,Nat.mul_one,Nat.one_mul,ite_eq_right (Nat.not_lt.mpr lo)]
    have hs' : Mode.rn.rint neg n 1 ((0:ℤ) - a + ((52:ℕ):ℤ)) = s := hs
    rw [show max ((a:ℤ) - ((0:ℕ):ℤ) - 0 + 0) (1 - ((1023:ℕ):ℤ)) = a by omega,hs']
    omega
  have le : (a + 1022) * 2^52 + s ≤ 2047 * 2^52 - 1 := by omega
  simp only [Fmt.round,ne,↓reduceIte,mag,hm,le]

/-- The conversion at instruction 116 is exact. -/
theorem raw_eq (hl : 2^31 ≤ m) (hu : m < 2^32) :
    (convertOp .rn).unspec [m * 2^32] = none ∧
      (convertOp .rn).apply [m * 2^32] = 1085 * 2^52 + m * 2^21 := by
  have r := round_word false (n := m * 2^32) (a := 63) (s := m * 2^21) (by omega)
    ((Nat.log2_eq_iff (by omega)).mpr ⟨by omega,by omega⟩) (by decide)
    (by
      rw [show ((0:ℤ) - ((63:ℕ):ℤ) + 52) = -((11:ℕ):ℤ) by norm_num,
        rint_shift false (Dvd.intro_left (m * 2^21) (by ring))]
      omega)
    (by omega)
  rw [show f64.sign false = 0 by rfl,Nat.zero_add] at r
  exact convertOp_of (by omega) r

/-- The final word of a positive `v` is its nearest binary64 word with the sign set. -/
theorem word_round (hv : 0 < v) (hl : v < 2^31) :
    f64.round .rn false false (.num true v 1 0) = some (word v) := by
  have ne : v ≠ 0 := by omega
  have a : v.log2 < 31 := (Nat.log2_lt ne).mpr hl
  have b := lead_bounds hv (show v < 2^32 by omega)
  have e : v * 2^(52 - v.log2) = lead v * 2^21 := by
    rw [lead,shift,Nat.mul_assoc,← Nat.pow_add,show 31 - v.log2 + 21 = 52 - v.log2 by omega]
  have r := round_word true (n := v) (a := v.log2) (s := lead v * 2^21) hv rfl (by omega)
    (by
      rw [show ((0:ℤ) - (v.log2:ℤ) + 52) = ((52 - v.log2 : ℕ) : ℤ) by omega,rint_scale,e])
    (by omega)
  have sg : f64.sign true = 2^63 := by decide +kernel
  rw [r]
  rw [word_pos hv]
  rw [magnitude,sg,shift,show v.log2 + 1022 = 1053 - (31 - v.log2) by omega]

/-- Register 114 reads `-v` exactly: the word decodes to the magnitude `v`, with a
negative sign unless `v` is zero. -/
theorem word_spec (hl : v < 2^31) : Represents (decide (0 < v)) (word v) v := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · exact ⟨0,-1074,by decide +kernel,by simp⟩
  · have h : InRange (v * (2:ℝ)^(0:ℤ)) := by
      rw [zpow_zero,mul_one]
      exact inRange_nat v (by omega)
    obtain ⟨w,hw,r⟩ := round_exact true v 0 (by omega) h
    rw [word_round hv hl] at hw
    cases hw
    rw [zpow_zero,mul_one] at r
    rwa [decide_eq_true hv]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.LiftConvert
