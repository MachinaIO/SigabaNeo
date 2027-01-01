import SigabaNeoStd.GPU.PTX.Block.Fields
import SigabaNeoStd.Lattices.GPU.Run.Bytes
import SigabaNeoStd.Lattices.GPU.Run.Words

namespace SigabaNeo.Lattices.GPU.Residue
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/- The bit-field insertion lemmas are adapted from upstream TfheCandidate. -/
theorem insertByte (x y d : ℕ) (hx : x < 2^d) (hy : y < 2^8) (hd : d ≤ 56) :
    (AluOp.bfi 64).apply [x,y,8,d] = 2^8*x+y := by
  have lt : 2^8*x+y < 2^64 := by
    have := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hd)
    omega
  rw [AluOp.apply,← Nat.mod_eq_of_lt lt]
  apply Block.restoreBits
  intro i _
  rw [Nat.testBit_two_pow_mul_add _ hy,Nat.mod_eq_of_lt (by omega : d < 256)]
  change (if 8 ≤ i ∧ i < 8+d then _ else _) = _
  split_ifs <;> try omega
  · rfl
  · rfl
  have a := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy
    (Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ i)))
  have b := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx
    (Nat.pow_le_pow_right (by decide) (by omega : d ≤ i-8)))
  exact a.trans b.symm

abbrev modulus : ℕ := 65537 * 79873

def draw33 (r : ByteArray) (i : ℕ) := (wordAt r i).toNat % 2^33

def oct (r : ByteArray) (i j : ℕ) := (byteAt r (8*i+j)).toNat

theorem oct_lt (r : ByteArray) (i j : ℕ) : oct r i j < 256 := UInt8.toNat_lt _

theorem draw33_bytes (r : ByteArray) (i : ℕ) (hr : 8*i+8 ≤ r.size) :
    256 * (256 * (256 * (256 * (oct r i 4 % 2) + oct r i 3) + oct r i 2) + oct r i 1) +
      oct r i 0 = draw33 r i := by
  have hRd : readU64LE r (8*i) = some (wordAt r i) := by
    have hs : 8*i+8 ≤ r.data.size := hr
    unfold wordAt readU64LE
    rw [dite_eq_left hs]; rfl
  have he (j : ℕ) (hj : j < 8) : oct r i j = (wordAt r i).toNat / 2^(8*j) % 256 := by
    obtain ⟨hpos,hv⟩ := readU64LE_byte_bits hRd j hj
    rw [oct, ← byteAt_eq _ _ hpos, hv]; rfl
  rw [he 4 (by decide), he 3 (by decide), he 2 (by decide), he 1 (by decide), he 0 (by decide)]
  unfold draw33
  omega

def limb (x m q : UInt64) := x - shrw 64 (hi64 x m) 16 * q

theorem limb_eq {x m q : ℕ} (hx : x < modulus) (hm : m < 2^64) (hq : 0 < q)
    (lo : 2^80 ≤ m*q) (hi : modulus*(m*q-2^80) < 2^80) :
    limb (UInt64.ofNat x) (UInt64.ofNat m) (UInt64.ofNat q) = UInt64.ofNat (x % q) := by
  have hx' : x < 2^64 := lt_trans hx (by decide)
  have hh : x*m / 2^64 < 2^64 :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt hx' hm)
  have div := recip_div (x := x) hq (by decide) lo
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hx.le) hi)
  have hl := Nat.div_mul_le_self x q
  unfold limb hi64
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hm,
    show (16:UInt64) = UInt64.ofNat 16 from rfl, shr_ofNat hh (by decide), Nat.div_div_eq_div_mul,
    show 2^64 * 2^16 = (2:ℕ)^80 from rfl, div, ← UInt64.ofNat_mul, ← UInt64.ofNat_sub hl]
  congr 1
  have := Nat.mod_add_div x q
  rw [Nat.mul_comm q] at this
  omega

abbrev lower (x : UInt64) := limb x 18446462603027742721 65537
abbrev upper (x : UInt64) := limb x 15135600510994067767 79873

theorem lower_eq {x : ℕ} (hx : x < modulus) :
    lower (UInt64.ofNat x) = UInt64.ofNat (x % 65537) :=
  limb_eq (m := 18446462603027742721) hx (by decide) (by decide) (by decide) (by decide)

theorem upper_eq {x : ℕ} (hx : x < modulus) :
    upper (UInt64.ofNat x) = UInt64.ofNat (x % 79873) :=
  limb_eq (m := 15135600510994067767) hx (by decide) (by decide) (by decide) (by decide)

/-- The two consecutive 32-bit stores are read back as one little-endian word. -/
def pair (a b : UInt64) := UInt64.ofNat (a.toNat % 2^32 + 2^32*(b.toNat % 2^32))

theorem pair_nat (a b : UInt64) :
    (pair a b).toNat = a.toNat % 2^32 + 2^32*(b.toNat % 2^32) := by
  rw [pair, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem pair_residues {x : ℕ} (hx : x < modulus) :
    (pair (lower (UInt64.ofNat x)) (upper (UInt64.ofNat x))).toNat =
      x % 65537 + 2^32*(x % 79873) := by
  rw [pair_nat, lower_eq hx, upper_eq hx, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  omega

def splitByte (z : UInt64) (i : ℕ) : UInt8 :=
  ((z >>> UInt64.ofNat (8*i)) &&& 0xff).toUInt8

theorem splitByte_nat (z : UInt64) {i : ℕ} (hi : i < 8) :
    (splitByte z i).toNat = z.toNat / 2 ^ (8*i) % 256 := by
  have he := u64_byte_extract_toNat z i hi
  rw [UInt8.toNat_toUInt64] at he
  exact he

theorem first_limb (a b : UInt64) (j : ℕ) (hj : j < 4) :
    Val.part (.num (a.toNat % 2^(8*4))) 8 j = some (splitByte (pair a b) (0+j)).toNat := by
  rw [splitByte_nat _ (by omega), pair_nat]
  simp only [Val.part, bits, Option.some.injEq]
  interval_cases j <;> omega

theorem second_limb (a b : UInt64) (j : ℕ) (hj : j < 4) :
    Val.part (.num (b.toNat % 2^(8*4))) 8 j = some (splitByte (pair a b) (4+j)).toNat := by
  rw [splitByte_nat _ (by omega), pair_nat]
  simp only [Val.part, bits, Option.some.injEq]
  interval_cases j <;> omega

def result (x : ℕ) := pair (lower (UInt64.ofNat x)) (upper (UInt64.ofNat x))

/-- The first successful draw, or two zero limbs and failure. -/
def scan (r : ByteArray) : ℕ → ℕ → Bool × UInt64
  | _, 0 => (false,0)
  | i, t+1 =>
    if draw33 r i < modulus then (true,result (draw33 r i)) else scan r (i+1) t

def status (found : Bool) : UInt32 := if found then 0 else 1

end SigabaNeo.Lattices.GPU.Residue
