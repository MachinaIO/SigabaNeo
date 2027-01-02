import SigabaNeoStd.Circuit.Unsigned.Operations

/-! A balanced lookup with a runtime address. The user of the tree supplies
the static routing for its leaves, including any padding or permutation. -/

namespace SigabaNeo.Fixed.Unsigned.Word

variable {C : Context} {n : ℕ}

def muxTree {m : ℕ} : ℕ → Word C m → (ℕ → Word C n) → Word C n
  | 0,_,f => f 0
  | d+1,k,f => choose ((k.slice 0 1).eq (.constant 1 0))
      (muxTree d (k.slice 1 m) (fun i => f (2*i)))
      (muxTree d (k.slice 1 m) (fun i => f (2*i+1)))

theorem bits_keyed {m : ℕ} (d : ℕ) (k : Word C m) (f : ℕ → Word C n) (x : C.Input) :
    (muxTree d k f).bits x = (f ((k.bits x).toNat % 2^d)).bits x := by
  induction d generalizing k f with
  | zero => rw [muxTree,pow_zero,Nat.mod_one]
  | succ d ih =>
    have lo : (k.slice 0 1).bits x = BitVec.ofNat 1 0 ↔ (k.bits x).toNat%2 = 0 := by
      rw [← BitVec.toNat_inj, bits_slice, BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
      rfl
    have hi : ((k.slice 1 m).bits x).toNat = (k.bits x).toNat/2 := by
      have h := (k.bits x).isLt
      rw [bits_slice,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (by omega : (k.bits x).toNat / 2^1 < 2^m),pow_one]
    simp only [muxTree,bits_choose,test_eq,bits_constant,decide_eq_true_eq,lo,ih,hi,
      pow_succ',Nat.mod_mul]
    split
    · rename_i h
      rw [h,Nat.zero_add]
    · rw [show (k.bits x).toNat%2 = 1 by omega,Nat.add_comm 1]

theorem bits_muxTree (d : ℕ) (k : U64 C) (f : ℕ → Word C n) (x : C.Input) :
    (muxTree d k f).bits x = (f ((k.value x).toNat % 2^d)).bits x :=
  bits_keyed d k f x

def addressBits (n : ℕ) := if n ≤ 1 then 0 else (n-1).log2+1

theorem addressBits_bound (n : ℕ) : n ≤ 2^(addressBits n) := by
  unfold addressBits
  split
  · simpa
  · have : n-1 < 2^((n-1).log2+1) := Nat.lt_log2_self
    omega

/-- Read a word or return a zero word on an invalid address. -/
def readOrZero (count : ℕ) (k : U64 C) (f : ℕ → Word C n) :=
  choose (k.lt (.lit (UInt64.ofNat count))) (muxTree (addressBits count) k f) (.constant n 0)

theorem bits_readOrZero {count : ℕ} (hc : count < 2^64) (k : U64 C) (f : ℕ → Word C n)
    (x : C.Input) :
    (readOrZero count k f).bits x =
      if (k.value x).toNat < count then (f (k.value x).toNat).bits x else 0 := by
  simp only [readOrZero,bits_choose,value_lt,value_lit,UInt64.toNat_ofNat',Nat.mod_eq_of_lt hc,
    decide_eq_true_eq,bits_muxTree,bits_constant]
  split
  · rename_i h
    rw [Nat.mod_eq_of_lt (h.trans_le (addressBits_bound _))]
  · rfl

end SigabaNeo.Fixed.Unsigned.Word
