import SigabaNeoStd.Circuit.RingOps.Direct.Gaussian.Test

/-! One attempt. Its tests share the leading bits of the magnitude, and its
value is routed from the sign and the magnitude without arithmetic. -/
namespace SigabaNeo.Circuit.Direct.Kernels

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Lattices.Algo.NegaG
open SigabaNeo.Lattices.Trapdoor.MP12
open Block Mersenne Compiler
open SigabaNeo.Tape (bitsVal bitsVal_lt)
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem tests_iff (x m : Nat) (l : List Bool) (i p : Nat) :
    Dyadic.tests x m i (l.drop (p*Dyadic.testBits x)) = true ↔
      ∀ q < i, Dyadic.evenRun (2*x) m (4*x) (2^(2*x))
        ((l.drop ((p+q)*Dyadic.testBits x)).take (Dyadic.testBits x)) = true := by
  induction i generalizing p with
  | zero => simp [Dyadic.tests]
  | succ i ih =>
    rw [Dyadic.tests,Bool.and_eq_true,List.drop_drop,
      show p*Dyadic.testBits x+Dyadic.testBits x = (p+1)*Dyadic.testBits x by
        rw [Nat.add_mul,Nat.one_mul],ih]
    constructor
    · rintro ⟨a,b⟩ q hq
      rcases q with _|q
      · exact a
      · have c := b q (by omega)
        rwa [show p+1+q = p+(q+1) by omega] at c
    · intro hh
      refine ⟨hh 0 (by omega),fun q hq => ?_⟩
      have c := hh (q+1) (by omega)
      rwa [show p+(q+1) = p+1+q by omega] at c

theorem accept_at (x : Nat) (att : List Bool) (y : Bus) (hl : att.length = Dyadic.attemptBits x)
    (hy : ∀ i < Dyadic.attemptBits x, y i = stream att i) :
    (gaussAccept x).run y 0 =
      Dyadic.tests x (word y 1 (2*x)) x (att.drop (1+Dyadic.magnitudeBits x)) := by
  have hA : Dyadic.attemptBits x =
      1+Dyadic.magnitudeBits x+x*Dyadic.testBits x := rfl
  apply Bool.eq_iff_iff.mpr
  have ht := tests_iff x (word y 1 (2*x)) (att.drop (1+Dyadic.magnitudeBits x)) x 0
  rw [Nat.zero_mul,List.drop_zero] at ht
  simp only [Nat.zero_add] at ht
  rw [ht,gaussAccept,seq_run,all_iff]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  have hb : q*Dyadic.testBits x+Dyadic.testBits x ≤ x*Dyadic.testBits x := by
    have a := Nat.mul_le_mul_right (Dyadic.testBits x) (Nat.succ_le_of_lt hq)
    rwa [Nat.succ_mul] at a
  rw [batch_one _ _ _ hq]
  let z := Pin.read y ∘ append (2*x) (bigEndian 1 (2*x))
    (pins (1+gaussMagnitude x+q*gaussTestBits x))
  have hm : bits (2*x) z = word y 1 (2*x) := by
    apply bits_nat (word_lt _ _ _)
    intro i hi
    simp only [z,append_read,append_left hi,bigEndian_read]
  have e := evenRun_bus x
    (((att.drop (1+Dyadic.magnitudeBits x)).drop (q*Dyadic.testBits x)).take (Dyadic.testBits x))
    z (by
      rw [List.length_take,List.length_drop,List.length_drop,hl]
      omega) (by
      intro i hi
      rw [slice_stream _ _ hi,stream_drop]
      simp only [z,append_read,append_right]
      change y (1+Dyadic.magnitudeBits x+q*Dyadic.testBits x+i) = _
      rw [hy _ (by omega),Nat.add_assoc])
  rw [hm] at e
  rw [e]

theorem attempt_at (x : Nat) (att : List Bool) (y : Bus)
    (hl : att.length = Dyadic.attemptBits x)
    (hy : ∀ i < Dyadic.attemptBits x, y i = stream att i) :
    Dyadic.attemptVal x att = if (gaussAccept x).run y 0 then
      some (if y 0 then -1-(word y 1 (Dyadic.magnitudeBits x) : ℤ)
        else (word y 1 (Dyadic.magnitudeBits x) : ℤ)) else none := by
  have hA : Dyadic.attemptBits x =
      1+Dyadic.magnitudeBits x+x*Dyadic.testBits x := rfl
  have hM : Dyadic.magnitudeBits x = x*x+2*x := rfl
  have hm : bitsVal (att.tail.take (Dyadic.magnitudeBits x)) =
      word y 1 (Dyadic.magnitudeBits x) := by
    rw [← List.drop_one]
    change fieldV att 1 _ = _
    rw [val_word att 1 _ (by omega)]
    exact word_congr (fun i hi => (hy _ (by omega)).symm)
  have hh : bitsVal ((att.tail.take (Dyadic.magnitudeBits x)).take (2*x)) =
      word y 1 (2*x) := by
    rw [List.take_take,min_eq_left (by omega),← List.drop_one]
    change fieldV att 1 _ = _
    rw [val_word att 1 _ (by omega)]
    exact word_congr (fun i hi => (hy _ (by omega)).symm)
  have hs : att.headD false = y 0 := by
    rw [hy 0 (by omega)]
    cases att <;> rfl
  rw [Dyadic.attemptVal]
  simp only [hm,hh,hs,accept_at x att y hl hy]

end SigabaNeo.Circuit.Direct.Kernels
