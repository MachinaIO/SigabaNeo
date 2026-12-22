import ExpLUT.InitRingSetup
import ExpLUT.InitRingCorrect

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace Fourier
variable {q : Nat} {z s : ZMod q}

def substSign (k i : Nat) : ZMod q := if (i*k)%32 < 16 then 1 else -1

/-- Substitution X ↦ X^k followed by reduction by X^16 + 1. -/
def substitute (k : Nat) (x : Vec (ZMod q)) : Vec (ZMod q) :=
  memo 16 fun j => ∑ i ∈ Finset.range 16,
    if (i*k)%16 = j then x i * substSign k i else 0

theorem eval_substitute (hz : z^16 = -1) (k : Nat) (x : Vec (ZMod q)) :
    evaluate (substitute k x) z = evaluate x (z^k) := by
  simp only [evaluate,substitute,memo_eq,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem ((i*k)%16) (Finset.mem_range.mpr (by omega))]
  · rw [ite_eq_left rfl,← pow_mul,Nat.mul_comm k i,← modpow hz (i*k)]
    unfold substSign
    split
    · rw [mul_one,show (i*k)%16=(i*k)%32 by omega]
    rw [show (i*k)%32 = 16+(i*k)%16 by omega,pow_add,hz,mul_assoc]
  intro j hj hne;rw [ite_eq_right (Ne.symm hne),zero_mul]

theorem odd_phase (hz : z^16 = -1) (i : Nat) : (z^(freq 1 i))^16 = -1 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul,hz]
  unfold freq
  rw [pow_add,pow_mul];ring

theorem slot_phase {k i : Nat} (hk : k ∈ [1,9,17,25]) (hi : i < 16) :
    freq 1 (sourceSlot i 16 k) = freq 1 i*k%32 := by
  have grid : ∀ k ∈ [1,9,17,25], ∀ i : Fin 16,
      freq 1 (sourceSlot i.val 16 k) = freq 1 i.val*k%32 := by decide +kernel
  exact grid k hk ⟨i,hi⟩

theorem automorphism (hz : z^16 = -1) (hs : 16*s = 1) (t : Nat)
    {k : Nat} (hk : k ∈ [1,9,17,25]) (x : Vec (ZMod q)) (j : Nat) (hj : j < 16) :
    (arithmetic z s).aut t k x j = substitute k x j := by
  unfold Ops.aut
  refine undo hz hs t _ _ ?_ j hj
  intro i hi
  rw [memo_eq,forward hz t x _ (slot_lt i k),forward hz t _ i hi,
    slot_phase hk hi,modpow hz,pow_mul,eval_substitute (odd_phase hz i)]

theorem aut_cast {a : Tables} {l t k : Nat} (ok : Valid a l) (ht : t < 2*l)
    {x : Vec Nat} (hx : Canonical a t x) (hk : k ∈ [1,9,17,25]) (j : Nat) (hj : j < 16) :
    let u := a.modular.aut t k x j
    u < a.q t ∧ (u : ZMod (a.q t)) = substitute k (liftVec (a.q t) x) j := by
  have hp := Nat.zero_lt_of_lt (hx 0 (by decide))
  have hom := cast_ops a t l hp
  have h : Agree (castRel a t) t ((localOps a).aut t k x)
      ((localRing a t).aut t k (liftVec (a.q t) x)) := by
    unfold Ops.aut
    apply hom.inverse ht
    intro i hi;rw [memo_eq,memo_eq]
    exact hom.forward ht (matches_lift hx) _ (slot_lt i k)
  have h' := h j hj rfl
  unfold localRing at h'
  rw [automorphism (ok.root t ht) (ok.norm t ht) t hk _ j hj] at h'
  exact h'
end Fourier
end ExpLUT.InitPTX.Ring
