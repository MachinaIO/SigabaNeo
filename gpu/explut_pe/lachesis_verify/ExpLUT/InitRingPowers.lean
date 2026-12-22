import ExpLUT.InitRingFixtures

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace Fixtures

/-- Bounded unrolling of the host's repeated-squaring power. -/
def power (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,v => v
  | n+1,x,e,v =>
    if e = 0 then v else
      power m n (x*x%m) (e/2) (if e%2 = 1 then v*x%m else v)

theorem power_ok {v m e : Nat} (x n : Nat) (hv : v < m) (he : e < 2^n) :
    power m n x e v = v*x^e%m := by
  have hp := Nat.zero_lt_of_lt hv
  induction n generalizing e x v with
  | zero =>
    rw [show e = 0 by omega,power,pow_zero,Nat.mul_one,Nat.mod_eq_of_lt hv]
  | succ n ih =>
    rw [power]; split
    next eq => rw [eq,pow_zero,Nat.mul_one,Nat.mod_eq_of_lt hv]
    rw [pow_succ] at he
    rw [ih _ (by split;exact Nat.mod_lt _ hp;exact hv) (by omega)]
    split
    next odd =>
      conv => rhs;rw [show e = 1 + 2*(e/2) by omega,pow_add,pow_one,pow_mul,sq,← mul_assoc]
      rw [Nat.mul_mod _ ((x*x%m)^(e/2)),Nat.mod_mod,← Nat.pow_mod,
        ← Nat.mul_mod]
    next even =>
      conv => rhs;rw [show e = 2*(e/2) by omega,pow_mul,sq]
      rw [Nat.mul_mod v ((x*x%m)^(e/2)),← Nat.pow_mod,← Nat.mul_mod]

def generator (t : Nat) := generators[t]?.getD 0
def test (t u : Nat) := power (fixture.q t) 30 u ((fixture.q t-1)/32) 1

theorem search : ∀ t : Fin 14, 2 ≤ generator t ∧ generator t < 12 ∧
    test t (generator t) = fixture.root t ∧
    ∀ u : Fin 12, 2 ≤ u.val → u.val < generator t →
      (test t u.val)^16 % fixture.q t ≠ fixture.q t - 1 := by
  decide +kernel

theorem inverse_init : ∀ t : Fin 14,
    power (fixture.q t) 30 16 (fixture.q t-2) 1 = fixture.normalization t ∧
    ∀ d : Fin 14, power (fixture.q t) 30 (fixture.q d) (fixture.q t-2) 1 = fixture.cross d t := by
  decide +kernel

theorem modulus (t : Fin 14) :
    512 < fixture.q t ∧ fixture.q t < 2^30 ∧ fixture.q t%32 = 1 := by
  have h : ∀ t : Fin 14, 512 < fixture.q t ∧ fixture.q t < 2^30 ∧ fixture.q t%32 = 1 :=
    by decide +kernel
  exact h t

theorem root_init (t : Fin 14) :
    2 ≤ generator t ∧
    generator t ^ ((fixture.q t-1)/32) % fixture.q t = fixture.root t ∧
    fixture.root t ^ 16 % fixture.q t = fixture.q t - 1 ∧
    ∀ u : Nat, 2 ≤ u → u < generator t →
      (u ^ ((fixture.q t-1)/32) % fixture.q t)^16 % fixture.q t ≠ fixture.q t - 1 := by
  obtain ⟨lo,hi,eq,prior⟩ := search t
  have size := modulus t
  have e (x : Nat) : test t x = x ^ ((fixture.q t-1)/32) % fixture.q t := by
    rw [test,power_ok _ _ (by omega) (by omega),Nat.one_mul]
  have h : ∀ t : Fin 14, fixture.root t ^ 16 % fixture.q t = fixture.q t - 1 := by decide +kernel
  refine ⟨lo,(e _).symm.trans eq,h t,?_⟩
  intro u hu lt;rw [← e u];exact prior ⟨u,by omega⟩ hu lt

end Fixtures
end ExpLUT.InitPTX.Ring
