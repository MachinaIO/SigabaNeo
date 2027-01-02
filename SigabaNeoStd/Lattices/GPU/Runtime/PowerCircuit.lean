import SigabaNeoStd.Lattices.GPU.Runtime.Power
import SigabaNeoStd.Lattices.GPU.Runtime.Network

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

/-! Variable exponents use the supplied bits from low to high. A public exponent
uses the same number of squarings as its bit length. The intermediate residues
feed the next round through shared wires. -/

namespace Network
open NatWire
variable {C : Context}

private def byBits (p : ℕ) : ℕ → ℕ → {C : Context} → NatWire C → NatWire C → NatWire C
  | 0, _, _, _, z => z.rem p
  | n+1, a, _, x, z =>
    x.share z fun e y ↦
      byBits p n (a*a%p) (e.shr 1)
        (mux ((e.rem 2).eq (lit 0)) y ((y.mul (lit a)).rem p))

private theorem byBits_eq (p n a : ℕ) (x z : NatWire C) (r : C.Input)
    (h : x.read r < 2^n) :
    (byBits p n a x z).read r = z.read r * a^(x.read r) % p := by
  induction n generalizing a C with
  | zero =>
    have hz : x.read r = 0 := by omega
    rw [byBits,read_rem,hz,pow_zero,Nat.mul_one]
  | succ n ih =>
    rw [byBits,← Power.halve]
    apply read_share
    intro D s e y he hy
    have lt : (e.shr 1).read s < 2^n := by
      rw [read_shr,he,pow_one,Nat.div_lt_iff_lt_mul (by decide),← pow_succ]
      exact h
    rw [ih _ _ _ _ lt]
    simp only [read_shr,pow_one,read_mux,test_eq,read_rem,read_lit,read_mul,he,hy,
      decide_eq_true_eq,Power.update]

def variablePower (a p : ℕ) (e : NatWire C) := byBits p e.width a e (lit 1)

theorem variablePower_eq (a p : ℕ) (e : NatWire C) (r : C.Input) :
    (variablePower a p e).read r = a^(e.read r) % p := by
  rw [variablePower,byBits_eq _ _ _ _ _ _ (e.bound _),read_lit,one_mul]

private def byIndex (p : ℕ) (x : NatWire C) : ℕ → ℕ → NatWire C
  | 0, _ => lit (1%p)
  | n+1, e =>
    (byIndex p x n (e/2)).share x fun a b ↦
      let sq := (a.mul a).rem p
      if e%2 = 0 then sq else (sq.mul b).rem p

private theorem byIndex_eq (p : ℕ) (x : NatWire C) (r : C.Input)
    (n e : ℕ) (h : e < 2^n) :
    (byIndex p x n e).read r = x.read r ^ e % p := by
  induction n generalizing e with
  | zero => rw [show e = 0 by omega,byIndex,read_lit,pow_zero]
  | succ n ih =>
    rw [byIndex]
    apply read_share
    intro D s a b ha hb
    rw [ih _ (by rw [pow_succ] at h; omega)] at ha
    have he : ∀ y : ℕ, (y%p * (y%p)) % p = y*y%p :=
      fun y ↦ by rw [Nat.mod_mul_mod,Nat.mul_mod_mod]
    simp only [apply_ite (fun z : NatWire D ↦ z.read s),read_rem,read_mul,ha,hb,he,
      Nat.mod_mul_mod,← pow_add]
    split
    · rw [show e/2+e/2 = e by omega]
    · rw [← pow_succ,show e/2+e/2+1 = e by omega]

def power (x : NatWire C) (e p : ℕ) := byIndex p x (e.log2+1) e

theorem power_eq (x : NatWire C) (e p : ℕ) (r : C.Input) :
    (power x e p).read r = x.read r ^ e % p :=
  byIndex_eq _ _ _ _ _ Nat.lt_log2_self

end Network

end SigabaNeo.Lattices.GPU.Runtime
