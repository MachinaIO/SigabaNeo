import SigabaNeoStd.Circuit.Unsigned.NatWire

/-! Field projections for packed buses. Offsets are fixed when the net is built. -/
namespace SigabaNeo.Fixed.Unsigned.Word

set_option autoImplicit false
variable {C : Context} {m n : ℕ}

def upper (m n : ℕ) (x : Word C (m+n)) := x.slice n m
def lower (m n : ℕ) (x : Word C (m+n)) := x.slice 0 n

theorem split_bits {x : Word C (m+n)} {r : C.Input} {a : BitVec m} {b : BitVec n}
    (e : x.bits r = a ++ b) :
    (upper m n x).bits r = a ∧ (lower m n x).bits r = b := by
  rw [upper,lower,bits_slice,bits_slice,e,BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right]
  exact ⟨rfl,rfl⟩

theorem scalar {x : Word C n} {r : C.Input} {v : ℕ}
    (e : x.bits r = BitVec.ofNat n v) (h : v < 2^n) :
    (NatWire.ofWord x).read r = v := by
  rw [NatWire.read_ofWord,e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

def asFlag (x : Word C 1) : Flag C := x.pin 0

theorem asFlag_eq {x : Word C 1} {r : C.Input} {v : Bool}
    (e : x.bits r = BitVec.ofNat 1 v.toNat) :
    x.asFlag.test r = v := by
  rw [asFlag,test_pin,e]
  cases v <;> rfl

end SigabaNeo.Fixed.Unsigned.Word
