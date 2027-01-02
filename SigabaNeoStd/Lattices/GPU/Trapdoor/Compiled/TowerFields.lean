import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ShapeFields
import SigabaNeoStd.Lattices.GPU.Reciprocal

/-! # Packed fields of an individual tower in the runtime basis -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled

open PtxSym.Block.Scalar

set_option exponentiation.threshold 1536

/-- Access to the low fields is unaffected by appending an aligned suffix. -/
theorem keep_low (q suffix : ℕ) {o w b : ℕ} (h : o+w ≤ b) :
    (q+2^b*suffix)/2^o%2^w = q/2^o%2^w := by
  have eq : 2^b = 2^o*(2^w*2^(b-(o+w))) := by
    rw [← Nat.mul_assoc,← pow_add,← pow_add,Nat.add_sub_of_le h]
  rw [eq,Nat.mul_assoc,Nat.mul_assoc,Nat.add_mul_div_left _ _ (by positivity),
    Nat.add_mul_mod_self_left]

namespace TowerFields

variable {s : Shape} {m : Modulus} {i : ℕ}

theorem prime (i : ℕ) (h : m.Valid s.n) :
    s.tower i m / 2^0 % 2^64 = m.p := by
  rw [Shape.tower,keep_low _ _ (by decide)]
  exact (pack_get 64 [m.p,m.psi,m.inv s.n,m.mu,m.mu/2^64] 0).trans (Nat.mod_eq_of_lt h.2.1)

theorem psi (i : ℕ) (h : m.Valid s.n) :
    s.tower i m / 2^64 % 2^64 = m.psi := by
  rw [Shape.tower,keep_low _ _ (by decide)]
  exact (pack_get 64 [m.p,m.psi,m.inv s.n,m.mu,m.mu/2^64] 1).trans
    (Nat.mod_eq_of_lt (h.2.2.2.2.1.trans h.2.1))

theorem inv (s : Shape) (i : ℕ) (m : Modulus) (h : m.Valid s.n) :
    s.tower i m / 2^128 % 2^64 = m.inv s.n := by
  rw [Shape.tower,keep_low _ _ (by decide)]
  exact (pack_get 64 [m.p,m.psi,m.inv s.n,m.mu,m.mu/2^64] 2).trans
    (Nat.mod_eq_of_lt ((Nat.sub_le ..).trans_lt h.2.1))

theorem mu_low (s : Shape) (i : ℕ) (m : Modulus) :
    s.tower i m / 2^192 % 2^64 = m.mu%2^64 := by
  rw [Shape.tower,keep_low _ _ (by decide)]
  exact pack_get 64 [m.p,m.psi,m.inv s.n,m.mu,m.mu/2^64] 3

theorem mu_high (s : Shape) (i : ℕ) (m : Modulus) :
    s.tower i m / 2^256 % 2^64 = m.mu/2^64 := by
  rw [Shape.tower,keep_low _ _ (by decide)]
  exact (pack_get 64 [m.p,m.psi,m.inv s.n,m.mu,m.mu/2^64] 4).trans
    (Nat.mod_eq_of_lt (DoubleWord.hi_lt (Reciprocal.reciprocal_lt _)))

theorem suffix (s : Shape) (i : ℕ) (m : Modulus) :
    s.tower i m / 2^320 = pack 64
      [i+2^32*s.length m,s.power m,s.liftHalf m,s.norm m,s.norm m/2^64] := by
  have lim : m.packed s.n < 2^320 := m.packed_lt _
  rw [Shape.tower,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt lim,Nat.zero_add]

theorem index (h : s.Valid) (hi : i < s.count) (m : Modulus) :
    s.tower i m / 2^320 % 2^32 = i := by
  have lt : i < 2^32 := by have := h.towers; omega
  rw [suffix,pack]
  omega

theorem length (h : s.Valid) (hi : i < s.count) (k : s.length m ≤ s.digits) :
    s.tower i m / 2^352 % 2^32 = s.length m := by
  have a := h.towers
  have b := h.digits
  rw [show 352 = 320+32 from rfl,pow_add,← Nat.div_div_eq_div_mul,suffix,pack]
  omega

end TowerFields
end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
