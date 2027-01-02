import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveSite
import SigabaNeoStd.Lattices.GPU.Trapdoor.Fields

/-! # The 192-bit scalar coin and the six local stores -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve.Coin

open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option exponentiation.threshold 1024

/-- The 192-bit comparison coin `coin((prefix << 38) | (a >> 26), b, d)`. -/
def value (p a b d : ℕ) : ℕ := p*2^166 + a/2^26*2^128 + b*2^64 + d

/-- The value agrees with the coin of `decode` in `Fields.lean`. -/
theorem value_decode (h : ℕ) [NeZero h] (r extra a b d : Word64) :
    value (r.val/2^38) a.val b.val d.val = (decode h (r,extra,a,b,d)).2.2.2.val := rfl

/-- The three words passed to `coin` in `cuda/fixed.cuh`, most significant first. -/
theorem value_words {p a b d : ℕ} (hp : p < 2^26) (ha : a < 2^64) :
    value p a b d = (p*2^38+a/2^26)*2^128 + b*2^64 + d ∧ p*2^38+a/2^26 < 2^64 := by
  unfold value
  omega

theorem value_lt {p a b d : ℕ} (hp : p < 2^26) (ha : a < 2^64) (hb : b < 2^64)
    (hd : d < 2^64) : value p a b d < 2^(32*6) := by
  unfold value
  omega

/-- The prefix is the top 26 bits of the coin. -/
theorem value_prefix {p a b d : ℕ} (ha : a < 2^64) (hb : b < 2^64) (hd : d < 2^64) :
    value p a b d / 2^166 = p := by
  unfold value
  omega

/-! ## Word arithmetic -/

/-- The upper half of a 64-bit register. -/
def upper (x : ℕ) : ℕ := (AluOp.shr 64 false).apply [x,32]

/-- The register `a >> 26`, before the prefix is injected. -/
def tail (a : ℕ) : ℕ := (AluOp.shr 64 false).apply [a,26]

/-- The register `(a >> 26) | (prefix << 38)`. -/
def top (p a : ℕ) : ℕ :=
  (AluOp.or 64).apply [tail a,(AluOp.shl 64).apply [(AluOp.cvt 64 32 false).apply [p],38]]

theorem upper_eq {x : ℕ} (hx : x < 2^64) : upper x = x/2^32 := by
  change (x % 2^64) >>> 32 = _
  rw [Nat.mod_eq_of_lt hx,Nat.shiftRight_eq_div_pow]

theorem tail_eq {a : ℕ} (ha : a < 2^64) : tail a = a/2^26 := by
  change (a % 2^64) >>> 26 = _
  rw [Nat.mod_eq_of_lt ha,Nat.shiftRight_eq_div_pow]

theorem top_eq (p : ℕ) {a : ℕ} (ha : a < 2^64) : top p a = 2^38*(p % 2^26) + a/2^26 := by
  have small : a/2^26 < 2^38 := by omega
  have left : (p % 2^32 % 2^64) <<< 38 % 2^64 = 2^38*(p % 2^26) := by
    rw [Nat.shiftLeft_eq]
    omega
  change (tail a ||| (p % 2^32 % 2^64) <<< 38 % 2^64) % 2^64 = _
  rw [tail_eq ha,left,Nat.lor_comm,← Nat.two_pow_add_eq_or_of_lt small]
  omega

variable {p a b d : ℕ}

theorem word0 :
    Fixed.word (value p a b d) 0 % 2^(8*4) = d % 2^(8*4) := by
  unfold Fixed.word value
  omega

theorem word1 (hd : d < 2^64) :
    Fixed.word (value p a b d) 1 % 2^(8*4) = upper d % 2^(8*4) := by
  rw [upper_eq hd]
  unfold Fixed.word value
  omega

theorem word2 (hd : d < 2^64) :
    Fixed.word (value p a b d) 2 % 2^(8*4) = b % 2^(8*4) := by
  unfold Fixed.word value
  omega

theorem word3 (hb : b < 2^64) (hd : d < 2^64) :
    Fixed.word (value p a b d) 3 % 2^(8*4) = upper b % 2^(8*4) := by
  rw [upper_eq hb]
  unfold Fixed.word value
  omega

/-- The store of `a >> 26` drops exactly the bits that the prefix would change. -/
theorem word4 (ha : a < 2^64) (hb : b < 2^64) (hd : d < 2^64) :
    Fixed.word (value p a b d) 4 % 2^(8*4) = tail a % 2^(8*4) := by
  rw [tail_eq ha]
  unfold Fixed.word value
  omega

theorem word5 (ha : a < 2^64) (hb : b < 2^64) (hd : d < 2^64) :
    Fixed.word (value p a b d) 5 % 2^(8*4) = upper (top p a) % 2^(8*4) := by
  rw [top_eq p ha,upper_eq (by omega)]
  unfold Fixed.word value
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve.Coin
