import SigabaNeoStd.Lattices.GPU.Run.Product.Values
import SigabaNeoStd.GPU.PTX.Words

/-! # Bounds for the upstream 114-bit reciprocal

The high word is truncated at bit 50 before the estimate is formed.
Each of the two truncations can lose one quotient unit. This is why
the kernel performs two conditional subtractions.
-/
namespace SigabaNeo.Lattices.GPU.Product
open PtxSym

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def reciprocal (q : ℕ) := 2^114 / q

theorem reciprocal_lt {q : ℕ} (h : 2^51 ≤ q) : reciprocal q < 2^64 := by
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr
  omega

theorem estimate {x q : ℕ} (hx : x < 2^114) (hq : 2^51 ≤ q) :
    let e := x/2^50 * reciprocal q / 2^64
    e*q ≤ x ∧ x < (e+3)*q := by
  intro e
  let a := x/2^50
  let r := reciprocal q
  have hp : 0 < q := by omega
  have ha : a < 2^64 := by dsimp [a]; omega
  have low : r*q ≤ 2^114 := Nat.div_mul_le_self _ _
  have high : 2^114 ≤ r*q + q := by
    have := Nat.div_add_mod (2^114) q
    rw [Nat.mul_comm] at this
    have := Nat.mod_lt (2^114) hp
    unfold r reciprocal
    omega
  have elow : e*2^64 ≤ a*r := Nat.div_mul_le_self _ _
  have ehigh : a*r < (e+1)*2^64 := by
    change a*r < (a*r/2^64+1)*2^64
    omega
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2^64)
    calc
      e*q*2^64 = e*2^64*q := by ring
      _ ≤ a*r*q := Nat.mul_le_mul_right _ elow
      _ = a*(r*q) := Nat.mul_assoc _ _ _
      _ ≤ a*2^114 := Nat.mul_le_mul_left _ low
      _ = a*2^50*2^64 := by rw [Nat.mul_assoc];rfl
      _ ≤ x*2^64 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self x (2^50))
  · apply Nat.lt_of_mul_lt_mul_right (a := 2^64)
    calc
      x*2^64 < (a+1)*2^50*2^64 := Nat.mul_lt_mul_of_pos_right
        (by dsimp [a];omega) (by decide)
      _ = (a+1)*2^114 := by rw [Nat.mul_assoc];rfl
      _ = a*2^114+2^114 := by ring
      _ ≤ a*(r*q+q)+2^64*q :=
        Nat.add_le_add (Nat.mul_le_mul_left _ high) (by omega)
      _ = a*r*q + a*q + 2^64*q := by ring
      _ ≤ (e+1)*2^64*q + 2^64*q + 2^64*q :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ ehigh.le)
          (Nat.mul_le_mul_right _ ha.le)) _
      _ = (e+3)*q*2^64 := by ring

/-- Joining the two disjoint PTX bit ranges retains bits 50 through 113. -/
theorem join_product {x y : UInt64} (h : y.toNat*x.toNat < 2^114) :
    (shrw 64 (y*x) 50 ||| shl64 (hi64 y x) 14).toNat = y.toNat*x.toNat / 2^50 := by
  let z := y.toNat*x.toNat
  have h₀ : z < 2^114 := h
  have h₁ : z/2^64 < 2^64 := by omega
  have h₂ : z/2^64 * 2^14 < 2^64 := by omega
  have left : (shrw 64 (y*x) 50).toNat = z%2^64 / 2^50 := by
    rw [shrw_toNat,UInt64.toNat_mul,Nat.mod_mod,
      show Nat.min ((50:UInt64).toNat % 2^32) 64 = 50 by decide,Nat.shiftRight_eq_div_pow]
  have right : (shl64 (hi64 y x) 14).toNat = z/2^64 * 2^14 := by
    rw [shl64,hi64,toNat_ofNat_lt h₁,
      show Nat.min ((14:UInt64).toNat % 2^32) 64 = 14 by decide,
      Nat.shiftLeft_eq,Nat.mod_eq_of_lt h₂,toNat_ofNat_lt h₂]
  have hl : z%2^64 / 2^50 < 2^14 := by omega
  rw [UInt64.toNat_or,left,right,Nat.or_comm,Nat.mul_comm,← Nat.two_pow_add_eq_or_of_lt hl]
  change _ = z/2^50
  omega

theorem correct_toNat (q z : UInt64) : (correct q z).toNat =
    if z.toNat < q.toNat then z.toNat else z.toNat - q.toNat := by
  rw [correct]
  split
  · rw [UInt64.sub_zero]
  · have := z.toNat_lt
    rw [UInt64.toNat_sub]
    omega

theorem two_corrections {z q : UInt64} (h : z.toNat < 3*q.toNat) :
    (correct q (correct q z)).toNat = z.toNat % q.toNat := by
  rw [correct_toNat,correct_toNat]
  by_cases h₁ : z.toNat < q.toNat
  · rw [ite_eq_left h₁,ite_eq_left h₁,Nat.mod_eq_of_lt h₁]
  rw [ite_eq_right h₁,Nat.mod_eq_sub_mod (by omega)]
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem mul_mod {x y q r : UInt64} (hq : 2^51 ≤ q.toNat) (hQ : q.toNat < 2^57)
    (hr : r.toNat = reciprocal q.toNat) (hx : x.toNat < q.toNat) (hy : y.toNat < q.toNat) :
    (mul q r x y).toNat = x.toNat*y.toNat % q.toNat := by
  let z := y.toNat*x.toNat
  let e := z/2^50 * reciprocal q.toNat / 2^64
  have hz : z < 2^114 := by
    change z < 2^57 * 2^57
    exact Nat.mul_lt_mul_of_lt_of_lt (hy.trans hQ) (hx.trans hQ)
  have est : e*q.toNat ≤ z ∧ z < (e+3)*q.toNat := estimate hz hq
  have bound : z-e*q.toNat < 3*q.toNat := by
    have h := est.2
    rw [Nat.add_mul] at h
    omega
  have rem : (estimateRem q r x y).toNat = z-e*q.toNat := by
    change (y*x - UInt64.ofNat ((shrw 64 (y*x) 50 ||| shl64 (hi64 y x) 14).toNat *
      r.toNat/2^64) * q).toNat = _
    rw [join_product hz,hr]
    have product : y*x = UInt64.ofNat z := by
      rw [show z = y.toNat*x.toNat from rfl,UInt64.ofNat_mul,UInt64.ofNat_toNat,UInt64.ofNat_toNat]
    have sub : UInt64.ofNat e * q = UInt64.ofNat (e*q.toNat) := by
      rw [UInt64.ofNat_mul,UInt64.ofNat_toNat]
    rw [product,sub,← UInt64.ofNat_sub est.1,toNat_ofNat_lt (by omega)]
  rw [mul,two_corrections (by rw [rem];exact bound),rem,Nat.mul_comm x.toNat]
  exact (Nat.add_mul_mod_self_right (z-e*q.toNat) e q.toNat).symm.trans
    (congrArg (· % q.toNat) (Nat.sub_add_cancel est.1))

end SigabaNeo.Lattices.GPU.Product
