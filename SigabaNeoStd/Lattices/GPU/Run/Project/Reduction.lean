import SigabaNeoStd.Lattices.GPU.Run.Raw.IO

namespace SigabaNeo.Lattices.GPU.Project
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

/-! Correctness of the reciprocal used by raw_modulus_conversion_rows_kernel.
The bound works also at the top of the unsigned word range. -/

def reciprocal (w q : ℕ) := (2^w - 1) / q

theorem reciprocal_lt (w q : ℕ) : reciprocal w q < 2^w := by
  have : 0 < 2^w := by positivity
  exact (Nat.div_le_self _ _).trans_lt (by omega)

theorem estimate {m x q : ℕ} (hx : x < m) (hq : 0 < q) :
    let a := x * ((m-1)/q) / m
    a * q ≤ x ∧ x < (a+2) * q := by
  let r := (m-1)/q
  intro a
  have hm : 0 < m := by omega
  have h₁ : r * q ≤ m := (Nat.div_mul_le_self _ _).trans (by omega)
  have h₂ : m ≤ r * q + q := by
    have h := Nat.div_add_mod (m-1) q
    rw [Nat.mul_comm] at h
    have := Nat.mod_lt (m-1) hq
    dsimp [r]
    omega
  have h₃ : a*m ≤ x*r := Nat.div_mul_le_self _ _
  have h₄ : x*r < (a+1)*m := by
    have := ((Nat.div_eq_iff hm).mp (show x*r/m = a from rfl)).2
    rw [Nat.add_mul,Nat.one_mul]
    omega
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hm
    calc
      a*q*m = a*m*q := by ring
      _ ≤ x*r*q := Nat.mul_le_mul_right _ h₃
      _ = x*(r*q) := Nat.mul_assoc _ _ _
      _ ≤ x*m := Nat.mul_le_mul_left _ h₁
  · apply Nat.lt_of_mul_lt_mul_right (a := m)
    calc
      x*m ≤ x*(r*q+q) := Nat.mul_le_mul_left _ h₂
      _ = x*r*q+x*q := by ring
      _ < (a+1)*m*q+m*q :=
        Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right h₄ hq) (Nat.mul_lt_mul_of_pos_right hx hq)
      _ = (a+2)*q*m := by ring

theorem correction {a x q : ℕ} (h : a*q ≤ x ∧ x < (a+2)*q) :
    (if x-a*q < q then x-a*q else x-a*q-q) = x%q := by
  have hr : (x-a*q)%q = x%q := by
    calc
      _ = (x-a*q+a*q)%q := (Nat.add_mul_mod_self_right _ _ _).symm
      _ = _ := by rw [Nat.sub_add_cancel h.1]
  rw [← hr]
  have := h.2
  rw [Nat.add_mul] at this
  split
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

/-- Exact intermediate widths of the u32 instructions through the final selp/sub. -/
def reduce32 (x q r : UInt64) : UInt64 :=
  let y := low32 x
  let z := low32 (y - low32 (high32 y r * q))
  low32 (z - (if (if z.toNat % 2^32 < q.toNat % 2^32 then (1:UInt64) else 0) = 0
    then q else 0))

theorem reduce32_eq {x q : ℕ} (hx : x < 2^32) (h : 0 < q) (hq : q < 2^32) :
    reduce32 (u x) (u q) (u (reciprocal 32 q)) = u (x%q) := by
  let r := reciprocal 32 q
  let a := x*r/2^32
  have hr : r < 2^32 := reciprocal_lt 32 q
  have est : a*q ≤ x ∧ x < (a+2)*q := estimate hx h
  have hi : high32 (u x) (u r) = u a := by
    rw [high32,toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),
      Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hr]
  have hz : x-a*q < 2^32 := by omega
  rw [reduce32,low32_ofNat hx,hi,← UInt64.ofNat_mul,low32_ofNat (est.1.trans_lt hx),
    ← UInt64.ofNat_sub est.1,low32_ofNat hz,toNat_ofNat_lt (by omega),
    toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt hz,Nat.mod_eq_of_lt hq,← correction est]
  by_cases hl : x-a*q < q
  · rw [ite_eq_left hl,ite_eq_right (by decide),UInt64.sub_zero,low32_ofNat hz,ite_eq_left hl]
  · rw [ite_eq_right hl,ite_eq_left rfl,← UInt64.ofNat_sub (by omega),
      low32_ofNat (by omega),ite_eq_right hl]


/-- The 64-bit instance uses mul.hi.u64 followed by mul.lo.u64. -/
def reduce64 (x q r : UInt64) : UInt64 :=
  let z := x - hi64 x r * q
  z - (if (if z.toNat < q.toNat then (1:UInt64) else 0) = 0 then q else 0)

theorem reduce64_eq {x q : ℕ} (hx : x < 2^64) (h : 0 < q) (hq : q < 2^64) :
    reduce64 (u x) (u q) (u (reciprocal 64 q)) = u (x%q) := by
  let r := reciprocal 64 q
  let a := x*r/2^64
  have hr : r < 2^64 := reciprocal_lt 64 q
  have est : a*q ≤ x ∧ x < (a+2)*q := estimate hx h
  have hi : hi64 (u x) (u r) = u a := by
    rw [hi64,toNat_ofNat_lt hx,toNat_ofNat_lt hr]
  rw [reduce64,hi,← UInt64.ofNat_mul,← UInt64.ofNat_sub est.1,toNat_ofNat_lt (by omega),
    toNat_ofNat_lt hq,← correction est]
  by_cases hl : x-a*q < q
  · rw [ite_eq_left hl,ite_eq_right (by decide),UInt64.sub_zero,ite_eq_left hl]
  · rw [ite_eq_right hl,ite_eq_left rfl,← UInt64.ofNat_sub (by omega),ite_eq_right hl]

end SigabaNeo.Lattices.GPU.Project
