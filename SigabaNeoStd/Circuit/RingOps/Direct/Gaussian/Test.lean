import SigabaNeoStd.Circuit.RingOps.Direct.Gaussian.Words

/-! One exponential test. The parity of the initial run of successes is a
chain of NAND gates from the last step to the first. -/
namespace SigabaNeo.Circuit.Direct.Kernels

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Lattices.Algo.NegaG
open SigabaNeo.Lattices.Trapdoor.MP12
open Block Mersenne Compiler
open SigabaNeo.Tape (bitsVal bitsVal_lt)
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The test result from step t with j steps remaining. -/
def runB (s : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | j+1, t => !(s t && runB s j (t+1))

theorem runB_congr {s r : Nat → Bool} (j t : Nat) (h : ∀ i, t ≤ i → i < t+j → s i = r i) :
    runB s j t = runB r j t := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    rw [runB,runB,h t (by omega) (by omega),ih (t+1) (fun i a b => h i (by omega) (by omega))]

theorem run_fold (n : Nat) (f : Bus) :
    (fold n 1 (constant 1) (fun t => pins (n-1-t)) nand).run f 0 = runB f n 0 := by
  have h := fold_invariant n 1 (constant 1) (fun t => pins (n-1-t)) nand f
    (fun t y => t ≤ n → y 0 = runB f t (n-t)) (fun _ => rfl) (by
      intro j hj y hy _
      have e : nand.run (append 1 y (Pin.read f ∘ pins (n-1-j))) 0 = !(y 0 && f (n-1-j)) := by
        simp [run,evaluate,append,pins,Pin.read]
      rw [e,hy (by omega),show n-(j+1) = n-1-j by omega,runB,show n-1-j+1 = n-j by omega,
        Bool.and_comm])
  simpa using h le_rfl

/-- A step of a test on the test bus. -/
def flagB (h : Nat) (z : Bus) (t : Nat) : Bool :=
  decide (word z (h+t*(h+h+h)) h < bits h z ∧ word z (h+t*(h+h+h)+h) h < bits h z ∧
    word z (h+t*(h+h+h)+h+h) h < if t = 0 then 2^h else word z (h+t*(h+h+h)-h) h)

theorem step_at (h t : Nat) (z : Bus) :
    (gaussStep h).run (Pin.read z ∘ gaussStepRoute h t) 0 = flagB h z t := by
  let p := h+t*(h+h+h)
  let prev := if t = 0 then 2^h else word z (p-h) h
  let y := Pin.read z ∘ gaussStepRoute h t
  have ey : y = append h (Pin.read z ∘ bigEndian p h) (append h (Pin.read z ∘ bigEndian (p+h) h)
      (append h (Pin.read z ∘ pins 0) (append (h+1) (Pin.read z ∘ bigEndian (p+h+h) h)
        (Pin.read z ∘ (if t = 0 then fun i => .lit (i = h) else bigEndian (p-h) h))))) := by
    simp only [y,gaussStepRoute,append_read,p]
  have y1 : ∀ i < h, y i = (word z p h).testBit i := by
    intro i hi
    rw [ey,append_left hi,bigEndian_read]
  have y2 : ∀ i < h, y (h+i) = (word z (p+h) h).testBit i := by
    intro i hi
    rw [ey,append_right,append_left hi,bigEndian_read]
  have y3 : ∀ i < h, y (2*h+i) = (bits h z).testBit i := by
    intro i hi
    rw [ey,show 2*h+i = h+(h+i) by omega,append_right,append_right,append_left hi,bits_at z hi]
    simp [pins,Pin.read]
  have y4 : ∀ i < h+1, y (3*h+i) = (word z (p+h+h) h).testBit i := by
    intro i hi
    rw [ey,show 3*h+i = h+(h+(h+i)) by omega,append_right,append_right,append_right,
      append_left hi,bigEndian_read]
  have y5 : ∀ i < h+1, y (3*h+(h+1+i)) = prev.testBit i := by
    intro i hi
    rw [ey,show 3*h+(h+1+i) = h+(h+(h+(h+1+i))) by omega,append_right,append_right,append_right,
      append_right]
    by_cases h0 : t = 0
    · simp [prev,h0,Pin.read,Nat.testBit_two_pow,eq_comm]
    · simp only [prev,ite_eq_right h0,bigEndian_read]
  have up : 2^h < 2^(h+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hprev : prev < 2^(h+1) := by
    by_cases h0 : t = 0
    · simp only [prev,ite_eq_left h0,up]
    · simp only [prev,ite_eq_right h0]
      exact (word_lt _ _ _).trans up
  have c1 : (via (append h (pins 0) (pins (2*h))) (lt h)).run y 0 =
      decide (word z p h < bits h z) := by
    rw [via_run]
    apply lt_bit _ (word_lt _ _ _) (bits_lt _ _)
    · intro i hi
      simp only [Function.comp_apply,append_left hi,pins,Pin.read,Nat.zero_add,y1 i hi]
    · intro i hi
      simp only [Function.comp_apply,append_right,pins,Pin.read,y3 i hi]
  have c2 : (seq (wire h) (lt h)).run y 0 = decide (word z (p+h) h < bits h z) := by
    rw [seq_run,wire_run]
    apply lt_bit _ (word_lt _ _ _) (bits_lt _ _)
    · intro i hi
      exact y2 i hi
    · intro i hi
      rw [← Nat.add_assoc,← Nat.two_mul,y3 i hi]
  have c3 : (seq (wire (3*h)) (lt (h+1))).run y 0 = decide (word z (p+h+h) h < prev) := by
    rw [seq_run,wire_run]
    apply lt_bit _ ((word_lt _ _ _).trans up) hprev
    · intro i hi
      exact y4 i hi
    · intro i hi
      exact y5 i hi
  change (gaussStep h).run y 0 = _
  rw [gaussStep,band_bit,band_bit,c1,c2,c3,flagB,Bool.decide_and,Bool.decide_and]

theorem test_at (x : Nat) (z : Bus) :
    (gaussTest x).run z 0 = runB (flagB (2*x) z) (4*x) 0 := by
  rw [gaussTest,seq_run,run_fold]
  apply runB_congr
  intro t _ ht
  rw [batch_one _ _ _ (by omega),step_at]

/-- The preceding rank of step t in a list of triples. -/
def prevS (h : Nat) (l : List Bool) (t : Nat) : Nat :=
  if t = 0 then 2^h else fieldV l (t*(h+h+h)-h) h

def flagS (h m : Nat) (l : List Bool) (t : Nat) : Bool :=
  decide (fieldV l (t*(h+h+h)) h < m ∧ fieldV l (t*(h+h+h)+h) h < m ∧
    fieldV l (t*(h+h+h)+h+h) h < prevS h l t)

private theorem ite_run (c : Prop) [Decidable c] (e : Bool) :
    (if c then !e else true) = !(decide c && e) := by
  by_cases h : c <;> simp [h]

theorem evenRun_eq (h m : Nat) (l : List Bool) (j t : Nat) :
    Dyadic.evenRun h m j (prevS h l t) (l.drop (t*(h+h+h))) = runB (flagS h m l) j t := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    have e1 : (l.drop (t*(h+h+h))).drop h = l.drop (t*(h+h+h)+h) := List.drop_drop ..
    have e2 : (l.drop (t*(h+h+h))).drop (h+h) = l.drop (t*(h+h+h)+h+h) := by
      rw [List.drop_drop]
      congr 1
      omega
    have e3 : (l.drop (t*(h+h+h))).drop (Dyadic.tripleBits h) = l.drop ((t+1)*(h+h+h)) := by
      rw [List.drop_drop,Dyadic.tripleBits,Nat.add_mul,Nat.one_mul]
    have e4 : fieldV l (t*(h+h+h)+h+h) h = prevS h l (t+1) := by
      rw [prevS,ite_eq_right (Nat.succ_ne_zero t),Nat.add_mul,Nat.one_mul,
        show t*(h+h+h)+(h+h+h)-h = t*(h+h+h)+h+h by omega]
    have i2 := ih (t+1)
    rw [← e4] at i2
    rw [Dyadic.evenRun]
    simp only [e1,e2,e3]
    change (if fieldV l (t*(h+h+h)) h < m ∧ fieldV l (t*(h+h+h)+h) h < m ∧
      fieldV l (t*(h+h+h)+h+h) h < prevS h l t then
        !Dyadic.evenRun h m j (fieldV l (t*(h+h+h)+h+h) h) (l.drop ((t+1)*(h+h+h))) else true) = _
    rw [i2]
    exact ite_run _ _

theorem flag_bus (h : Nat) (l : List Bool) (z : Bus) {n t : Nat} (hl : l.length = n*(h+h+h))
    (ht : t < n) (hz : ∀ i < n*(h+h+h), z (h+i) = stream l i) :
    flagS h (bits h z) l t = flagB h z t := by
  have hb : t*(h+h+h)+(h+h+h) ≤ n*(h+h+h) := by
    have a := Nat.mul_le_mul_right (h+h+h) (Nat.succ_le_of_lt ht)
    rwa [Nat.succ_mul] at a
  have e1 := field_bus l z h (t*(h+h+h)) h _ hl (by omega) hz
  have e2 := field_bus l z h (t*(h+h+h)+h) h _ hl (by omega) hz
  have e3 := field_bus l z h (t*(h+h+h)+h+h) h _ hl (by omega) hz
  simp only [← Nat.add_assoc] at e2 e3
  by_cases h0 : t = 0
  · simp only [flagS,flagB,prevS,ite_eq_left h0,e1,e2,e3]
  · have le : h+h+h ≤ t*(h+h+h) := Nat.le_mul_of_pos_left _ (by omega)
    have e4 := field_bus l z h (t*(h+h+h)-h) h _ hl (by omega) hz
    rw [show h+(t*(h+h+h)-h) = h+t*(h+h+h)-h by omega] at e4
    simp only [flagS,flagB,prevS,ite_eq_right h0,e1,e2,e3,e4]

theorem evenRun_bus (x : Nat) (l : List Bool) (z : Bus) (hl : l.length = Dyadic.testBits x)
    (hz : ∀ i < Dyadic.testBits x, z (2*x+i) = stream l i) :
    Dyadic.evenRun (2*x) (bits (2*x) z) (4*x) (2^(2*x)) l = (gaussTest x).run z 0 := by
  have h := evenRun_eq (2*x) (bits (2*x) z) l (4*x) 0
  rw [prevS,ite_eq_left rfl,Nat.zero_mul,List.drop_zero] at h
  rw [h,test_at]
  apply runB_congr
  intro t _ ht
  exact flag_bus (2*x) l z (n := 4*x) hl (by omega) hz

end SigabaNeo.Circuit.Direct.Kernels
