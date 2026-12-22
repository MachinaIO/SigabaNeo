import ExpLUT.InitRingReconstruct

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000


namespace Fixtures
namespace Host

def reciprocal (q : Nat) := (B-1)/q
def rest (q : Nat) := (B-1)%q+1

theorem identity : ∀ t : Fin 14,
    let q := fixture.q t
    reciprocal q < B ∧ rest q < q ∧ reciprocal q * q + rest q = B := by
  decide +kernel

def initialPair (w : Words) (off v q : Nat) :=
  w .cfg off % B = v ∧
    w .cfg (off+8) % B = ExpLUT.factor v q (reciprocal q) (rest q)

theorem pair {w : Words} {off v t : Nat} (ht : t < 14) (hv : v < fixture.q t)
    (h : initialPair w off v (fixture.q t)) : PairAt w off v (fixture.q t) := by
  obtain ⟨hv',hr,eq⟩ := identity ⟨t,ht⟩
  have hq : fixture.q t < 2^30 := (modulus ⟨t,ht⟩).2.1
  exact ⟨hv,h.1,h.2.trans (factor_eq hv (by omega) hv' hr eq)⟩

def twiddle (t : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => twiddle t j * test t (generator t) % fixture.q t

theorem powers {t : Nat} (ht : t < 14) (j : Nat) :
    twiddle t j = fixture.power t j := by
  have hp : 512 < fixture.q t := (modulus ⟨t,ht⟩).1
  have hr : test t (generator t) = fixture.root t := (search ⟨t,ht⟩).2.2.1
  unfold Tables.power
  induction j with
  | zero => rw [twiddle,pow_zero,Nat.mod_eq_of_lt (by omega)]
  | succ j ih => rw [twiddle,ih,hr,pow_succ,Nat.mod_mul_mod]

def invPower (t x : Nat) := power (fixture.q t) 30 x (fixture.q t - 2) 1

theorem inv_lt {t : Nat} (ht : t < 14) (x : Nat) : invPower t x < fixture.q t := by
  have h : 512 < fixture.q t ∧ fixture.q t < 2^30 := ((modulus ⟨t,ht⟩).imp_right And.left)
  rw [invPower,power_ok _ _ (by omega) (by omega)]
  exact Nat.mod_lt _ (by omega)

/-- Contents of the consumed table slots from the host initialization
recurrences, prior to device execution. Padding and unused slots are free. -/
structure Header (l : Nat) (w : Words) : Prop where
  modulusAt : ∀ t < 2*l, w .cfg (Layout.modulus t) % B = fixture.q t
  quot : ∀ t < 2*l, w .cfg (Layout.reciprocal l t) % B = reciprocal (fixture.q t)
  rem : ∀ t < 2*l, w .cfg (Layout.rest l t) % B = rest (fixture.q t)
  twist : ∀ t < 2*l, ∀ j < 32, initialPair w (Layout.psi l t j) (twiddle t j) (fixture.q t)
  invN : ∀ t < 2*l, initialPair w (Layout.invN l t) (invPower t 16) (fixture.q t)
  cross : ∀ d < 2*l, l ≤ d → ∀ t < d,
    initialPair w (Layout.inv l d t) (invPower t (fixture.q d)) (fixture.q t)

variable {b : Bool} {w : Words}

theorem header (h : Header (setupMode b).L w) : Encoded (setupMode b).L w fixture := by
  have lim : 2*(setupMode b).L ≤ 14 := by cases b <;> decide
  refine ⟨?_,h.modulusAt,?_,?_,?_,?_⟩
  · intro t ht; have := size ht;omega
  · intro t ht j hj
    have z := h.twist t ht j hj
    rw [powers (by omega)] at z
    exact pair (by omega) (Nat.mod_lt _ (by have := size ht;omega)) z
  · intro t ht
    have eq : invPower t 16 = fixture.normalization t := (inverse_init ⟨t,by omega⟩).1
    rw [← eq]
    exact pair (by omega) (inv_lt (by omega) _) (h.invN t ht)
  · intro d hd lo t ht
    have eq : invPower t (fixture.q d) = fixture.cross d t :=
      (inverse_init ⟨t,by omega⟩).2 ⟨d,by omega⟩
    rw [← eq]
    exact pair (by omega) (inv_lt (by omega) _) (h.cross d hd lo t ht)
  intro t ht
  dsimp only
  rw [h.rem t ht,h.quot t ht]
  exact (identity ⟨t,by omega⟩).2

theorem weight_pair {d t : Nat} (hd : d < 3*(setupMode b).L) (ht : t < 2*(setupMode b).L)
    (init : initialPair w (Layout.weight (setupMode b).L d t)
      (hostWeight (setupMode b).L d t) (fixture.q t)) :
    PairAt w (Layout.weight (setupMode b).L d t) ((basis b).weight d t) (fixture.q t) := by
  have eq : hostWeight (setupMode b).L d t = (basis b).weight d t := host_match b ⟨d,hd⟩ ⟨t,ht⟩
  rw [eq] at init
  refine pair (by cases b <;> simp [Mode.L] at ht <;> omega) ?_ init
  have := size ht
  have hi := Int.emod_lt_of_pos (centeredWeight (setupMode b).L d)
    (show 0 < (fixture.q t : Int) by omega)
  unfold basis; dsimp only;omega

end Host
end Fixtures
end ExpLUT.InitPTX.Ring
