import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionLayout
import SigabaNeoStd.GPU.PTX.Block.Fields

/-! # Windows of the 352-bit sum and the 512-bit product -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 32768
set_option maxHeartbeats 4500000


set_option exponentiation.threshold 1024

namespace Window

def shr (x b : ℕ) := AluOp.apply (.shr 64 false) [x,b]
def low (x : ℕ) := (x &&& 4294967295)%2^64

def pair (x k : ℕ) := ((Fixed.word x (k+1) <<< 32)%2^64 ||| extend (Fixed.word x k))%2^64
def raw (x k b : ℕ) := shr (pair x k) b

def padded (x k b : ℕ) :=
  let bottom := extend (if k < 11 then Fixed.word x k else 0)
  shr (if k+1 < 11 then ((Fixed.word x (k+1) <<< 32)%2^64 ||| bottom)%2^64 else bottom) b

def slice (x q b : ℕ) := (x/2^(32*q+b))%2^256

variable {x b i k n : ℕ}

theorem cover (hk : k < n) (x : ℕ) :
    Fixed.word (x%2^(32*n)) k = Fixed.word x k := by
  have size : 2^(32*n) = 2^(32*k)*2^(32*n-32*k) := by rw [← pow_add]; congr 1;omega
  rw [Fixed.word,Fixed.word,size,Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]

theorem zero (hx : x < 2^(32*n)) (big : n ≤ k) : Fixed.word x k = 0 := by
  have lt : x < 2^(32*k) := hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Fixed.word,Nat.div_eq_of_lt lt,Nat.zero_mod]

theorem low_eq (x : ℕ) : low x = x%2^32 := by
  rw [low,show (4294967295:ℕ) = 2^32-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem pad_eq (hx : x < 2^352) (k b : ℕ) : padded x k b = raw x k b := by
  simp only [padded,raw,pair]
  by_cases last : k+1 < 11
  · rw [ite_eq_left last,ite_eq_left (by omega : k < 11)]
  have hi := zero (n:=11) (k:=k+1) hx (by omega)
  have lo : (if k < 11 then Fixed.word x k else 0) = Fixed.word x k := by
    split
    · rfl
    · exact (zero (n:=11) hx (by omega)).symm
  simp only [lo,ite_eq_right last,hi,Nat.zero_shiftLeft,Nat.zero_mod,Nat.zero_or,
    extend_eq (Fixed.word_lt _ _),Nat.mod_eq_of_lt ((Fixed.word_lt _ _).trans (show 2^32 < 2^64 by decide))]

theorem two (x k : ℕ) :
    2^32*Fixed.word x (k+1)+Fixed.word x k = x/2^(32*k)%2^64 := by
  unfold Fixed.word
  rw [show 32*(k+1) = 32*k+32 by omega,pow_add,← Nat.div_div_eq_div_mul]
  omega

theorem pair_eq (x k : ℕ) : pair x k = x/2^(32*k)%2^64 := by
  have h := Fixed.word_lt x (k+1)
  rw [pair,Nat.shiftLeft_eq,Nat.mul_comm,extend_eq (Fixed.word_lt _ _),
    Nat.mod_eq_of_lt (show 2^32*Fixed.word x (k+1) < 2^64 by omega),
    ← Nat.two_pow_add_eq_or_of_lt (Fixed.word_lt x k) _,two,Nat.mod_mod]

theorem bfi (x k : ℕ) :
    AluOp.apply (.bfi 64) [Fixed.word x (k+1),Fixed.word x k,32,32] = pair x k := by
  have e := bfi64_ok (u (Fixed.word x (k+1))) (u (Fixed.word x k)) 32 32
  have small (i : ℕ) : (u (Fixed.word x i)).toNat = Fixed.word x i :=
    toNat_ofNat_lt ((Fixed.word_lt _ _).trans (by decide))
  rw [small,small] at e
  rw [pair_eq,← two]
  change AluOp.apply (.bfi 64) [_,_,(32:UInt64).toNat,(32:UInt64).toNat] = _
  rw [e]
  change (UInt64.ofNat (joinBits 32 (u (Fixed.word x (k+1))).toNat
    (u (Fixed.word x k)).toNat % 2^64)).toNat = _
  rw [small,small,joinBits,Nat.mod_eq_of_lt (Fixed.word_lt _ _),UInt64.toNat_ofNat',two]
  omega

theorem shr_eq (hx : x < 2^64) (hb : b < 32) : shr x b = x / 2^b := by
  change (x%2^64) >>> Nat.min (b%2^32) 64 = _
  rw [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt (by omega),show Nat.min b 64 = b from Nat.min_eq_left (by omega),
    Nat.shiftRight_eq_div_pow]

theorem raw_eq (hb : b < 32) (x q : ℕ) (hi : i < 8) :
    raw x (q+i) b % 2^32 = Fixed.word (slice x q b) i := by
  have e := cover (n:=8) hi (x/2^(32*q+b))
  rw [slice,e,raw,pair_eq,shr_eq (Nat.mod_lt _ (by decide)) hb]
  have split : (2:ℕ)^64 = 2^b*2^(64-b) := by rw [← pow_add];congr 1;omega
  rw [split,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega)),
    Fixed.word,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,← pow_add,← pow_add,
    show 32*(q+i)+b = 32*q+b+32*i by omega]

theorem narrow_eq (hb : b < 32) (x q : ℕ) (hi : i < 8) :
    IntOp.narrow (raw x (q+i) b) = Fixed.word (slice x q b) i := by
  rw [IntOp.narrow, Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64), raw_eq hb _ _ hi]

theorem padded_eq (hx : x < 2^352) (hb : b < 32) (q : ℕ) (hi : i < 8) :
    IntOp.narrow (padded x (q+i) b) = Fixed.word (slice x q b) i := by
  rw [pad_eq hx,narrow_eq hb _ _ hi]

end Window


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
