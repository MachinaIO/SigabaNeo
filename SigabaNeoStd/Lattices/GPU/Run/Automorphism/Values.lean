import SigabaNeoStd.Lattices.GPU.Run.Words

namespace SigabaNeo.Lattices.GPU.Automorphism
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

/-! Slots are in the bit-reversed evaluation order used by the upstream
ring functor. The exponent product is a machine word, even for an
arbitrary scalar port. No assumption about parity is needed for readback. -/

structure Param where
  depth : ℕ
  rows : ℕ
  positive : 0 < rows
  limit : 2^depth * rows ≤ (2^31-1)*256

def reverse (d x a : ℕ) : ℕ :=
  match d with
  | 0 => a
  | j+1 => reverse j (x/2) (2*a + x%2)

theorem reverse_bound (d x a : ℕ) : reverse d x a < 2^d*(a+1) := by
  induction d generalizing x a with
  | zero => simp [reverse]
  | succ d ih =>
    rw [reverse, pow_succ, Nat.mul_assoc]
    exact (ih _ _).trans_le (Nat.mul_le_mul_left _ (by omega))

theorem reverse_lt (d x : ℕ) : reverse d x 0 < 2^d := by
  simpa using reverse_bound d x 0

namespace Param

variable (p : Param)
def degree := 2^p.depth
def count := p.degree*p.rows
def params := [UInt64.ofNat p.count,UInt64.ofNat p.degree]
def slot (i : ℕ) := i%p.degree
def offset (i : ℕ) := i - p.slot i
def odd (i : ℕ) := UInt64.ofNat (2*reverse p.depth (p.slot i) 0+1)
def modulus := UInt64.ofNat (2*p.degree)
def exponent (k : UInt64) (i : ℕ) := p.odd i * k % p.modulus
def sourceSlot (k : UInt64) (i : ℕ) :=
  reverse p.depth ((p.exponent k i).toNat / 2) 0
def source (k : UInt64) (i : ℕ) := p.offset i + p.sourceSlot k i
def output (k x : ℕ → UInt64) (i : ℕ) := x (p.source (k 0) i)

theorem degree_pos : 0 < p.degree := by unfold degree; positivity

theorem pos : 0 < p.count := Nat.mul_pos p.degree_pos p.positive

theorem small : p.count < 2^60 := by
  have h : p.count ≤ (2^31-1)*256 := p.limit
  omega

theorem degree_lt : p.degree < 2^60 :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_right _ p.positive) p.small

theorem depth_lt : p.depth+1 < 64 := by
  by_contra! h
  exact p.degree_lt.not_ge (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

theorem modulus_eq : p.modulus.toNat = 2*p.degree :=
  by rw [modulus, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := p.degree_lt; omega)]

theorem modulus_pos : 0 < p.modulus.toNat := by
  rw [p.modulus_eq]
  exact Nat.mul_pos (by decide) p.degree_pos

theorem slot_le (i : ℕ) : p.slot i ≤ i := Nat.mod_le _ _

theorem sourceSlot_lt (k : UInt64) (i : ℕ) : p.sourceSlot k i < p.degree :=
  reverse_lt _ _

theorem source_lt (k : UInt64) {i : ℕ} (hi : i < p.count) : p.source k i < p.count := by
  have hr : i / p.degree < p.rows :=
    Nat.div_lt_of_lt_mul hi
  have he : p.offset i = p.degree*(i/p.degree) := by
    unfold offset slot
    have := Nat.div_add_mod i p.degree
    omega
  rw [source,he]
  calc
    _ < p.degree*(i/p.degree) + p.degree := Nat.add_lt_add_left (p.sourceSlot_lt k i) _
    _ = p.degree*(i/p.degree+1) := (Nat.mul_succ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hr

end Param

end SigabaNeo.Lattices.GPU.Automorphism
