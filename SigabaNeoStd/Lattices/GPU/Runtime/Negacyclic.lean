import SigabaNeoStd.Lattices.GPU.Runtime.BitReverse
import SigabaNeoStd.Lattices.GPU.Runtime.Multiword
import SigabaNeoStd.Lattices.GPU.Runtime.Mod64

namespace SigabaNeo.Lattices.GPU.Runtime
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

/-! Indices in an individual negacyclic polynomial. The evaluation
ordering is shared with the standard-library NTT. -/
open Regs Reduction DoubleWord
local notation "B" => (2^64 : ℕ)

namespace Shape
def period (s : Shape) := 2*s.degree
def j (s : Shape) (i : ℕ) := i%s.degree
def position (s : Shape) (i k : ℕ) := i-s.j i+k
def exponent (s : Shape) (i : ℕ) := 2*BitReverse.rev s.degree (s.j i)+1
def RadixTwo (s : Shape) := 2^s.degree.log2 = s.degree

variable {s : Shape} {i k : ℕ}

theorem Valid.degree_lt (h : s.Valid) : s.degree < 2^62 :=
  (Nat.le_mul_of_pos_right _ h.limbs).trans_lt
    ((Nat.le_mul_of_pos_left _ h.polys).trans_lt h.bound)

theorem Valid.period (h : s.Valid) : 0 < s.period ∧ s.period < B := by
  have := h.degree_lt
  have := h.degree
  unfold Shape.period
  omega

theorem Valid.shift (h : s.Valid) : scaled s.degree 1 = s.period := by
  rw [scaled_eq (by decide),pow_one,Nat.mul_comm]
  exact Nat.mod_eq_of_lt h.period.2

theorem Valid.j (h : s.Valid) (i : ℕ) : s.j i < s.degree := Nat.mod_lt _ h.degree

theorem position_eq (s : Shape) (i k : ℕ) :
    s.position i k = i/s.degree*s.degree+k := by
  have := Nat.div_add_mod' i s.degree
  unfold position j;omega

theorem Valid.position (h : s.Valid) (hi : i < s.count) (hk : k < s.degree) :
    s.position i k < s.count := by
  rw [position_eq]
  rw [Shape.count,Shape.stride,Nat.mul_comm s.degree,← Nat.mul_assoc] at hi ⊢
  exact Coord.pack (Coord.unpack hi h.degree) hk

theorem Valid.location (h : s.Valid) (hi : i < s.count) (hk : k < s.degree) :
    plus k (minus i (s.j i)) = s.position i k := by
  have b := (h.position hi hk).trans (h.bound.trans (by decide : 2^62 < B))
  have l : s.j i ≤ i := Nat.mod_le ..
  rw [plus_eq,minus_eq _ _ (by unfold base;omega),Nat.add_mod_mod]
  unfold base
  unfold Shape.position at *
  omega

theorem exponent_lt (pow : s.RadixTwo) (i : ℕ) : s.exponent i < s.period := by
  have a := BitReverse.rev_lt pow (s.j i)
  unfold Shape.exponent Shape.period;omega

theorem Valid.order (h : s.Valid) (pow : s.RadixTwo) (i : ℕ) :
    BitReverse.order s.degree (s.j i) = s.exponent i :=
  BitReverse.order_eq pow h.period.2 (h.j i)

end Shape
end SigabaNeo.Lattices.GPU.Runtime
