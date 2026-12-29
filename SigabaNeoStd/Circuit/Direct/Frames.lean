import SigabaNeoStd.Circuit.Direct.Draws

/-! Count words in a framed transcript. Each data bit is preceded by a
one, and a zero in a tag position ends the word. The scan ignores the
value of the payload. It uses a flag and a binary counter. -/
namespace SigabaNeo.Circuit.Direct
open Ops Block
set_option autoImplicit false

namespace Frames

def tick (w : Nat) : Block :=
  let skip := wire 0
  let bit := wire (w+1)
  let inc := band (inv skip) (inv bit)
  pair 1 (band (inv skip) bit)
    (seq (pair w (wire 1) (pair 1 inc (constant 0))) (add w))

def count (n w : Nat) : Block :=
  seq (fold n (w+1) (constant 0) (fun t _ => .input t) (tick w)) (wire 1)

theorem work (n w : Nat) : (count n w).work =
    n * (7 + if w = 0 then 0 else 5+(w-1)*9) := by
  rw [← add_work]
  change 0 + n * (3 + (0 + (4+0) + (add w).work)) + 0 = _
  simp; left; omega

private def step (w : Nat) (s : Signals) (b : Bool) :=
  (tick w).evaluate (append (w+1) s.read (fun _ => b))

private def Valid (w : Nat) (s : Signals) (skip : Bool) (n : Nat) :=
  s.read 0 = skip ∧ ∀ i < w, s.read (1+i) = n.testBit i

private theorem advance {w : Nat} {s : Signals} {skip : Bool} {n : Nat}
    (h : Valid w s skip n) (b : Bool) :
    Valid w (step w s b) (!skip && b) (n + (!skip && !b).toNat) := by
  let x := append (w+1) s.read (fun _ => b)
  let inc := band (inv (wire 0)) (inv (wire (w+1)))
  have hb : inc.run x 0 = (!skip && !b) := by
    simp [inc,wire,band,inv,gate,via,run,evaluate,pins,Pin.read,x,append,h.1]
  constructor
  · change (band (inv (wire 0)) (wire (w+1))).run x 0 = _
    simp [wire,band,inv,gate,via,run,evaluate,pins,Pin.read,x,append,h.1]
  intro j hj
  let y := append w ((wire 1).run x) (append 1 (inc.run x) ((constant 0).run x))
  change append 1 _ ((add w).run y) (1+j) = _
  rw [append,ite_eq_right (by omega),Nat.add_sub_cancel_left]
  apply add_low _ _ _ _ _ j hj
  · intro i hi
    simp [y,wire,run,evaluate,pins,Pin.read,x,append,hi,show 1+i<w+1 by omega,h.2 i hi]
  · intro i hi
    simp only [y,append,show ¬ w+i<w by omega,↓reduceIte,Nat.add_sub_cancel_left]
    cases i with
    | zero => simp [hb,Nat.testBit_zero]; cases skip <;> cases b <;> rfl
    | succ i =>
      cases skip <;> cases b <;> simp [constant,literal,run,evaluate,Pin.read,Nat.testBit_succ]

private theorem frame {w : Nat} {s : Signals} {n : Nat} (h : Valid w s false n)
    (x : List Bool) : Valid w ((frameBits x).foldl (step w) s) false (n+1) := by
  induction x generalizing s with
  | nil => exact advance h false
  | cons b xs ih =>
    apply ih
    have e := advance (advance h true) b
    simpa using e

private theorem transcript {w : Nat} {s : Signals} {n : Nat} (h : Valid w s false n)
    (xs : List (List Bool)) :
    Valid w ((encodeTuple xs).foldl (step w) s) false (n+xs.length) := by
  induction xs generalizing s n with
  | nil => exact h
  | cons a as ih =>
    rw [encodeTuple_cons,List.foldl_append,List.length_cons,show n+(as.length+1)=n+1+as.length by omega]
    exact ih (frame h a)

theorem count_bit (xs : List (List Bool)) (w i : Nat) (hi : i < w) :
    (count (encodeTuple xs).length w).run (fun j => (encodeTuple xs).getD j false) i =
      xs.length.testBit i := by
  let bs := encodeTuple xs
  let x := fun j => bs.getD j false
  let init := (constant 0).evaluate x
  have h : Valid w init false 0 := by
    simp [Valid,init,constant,evaluate,literal,Pin.read]
  have eq : (List.range bs.length).map x = bs := by
    apply List.ext_getElem (by simp)
    intro j hj hj'
    simp [x,List.getD,hj']
  have good := (transcript h xs).2 i hi
  rw [Nat.zero_add] at good
  change ((bs.foldl (step w) init).read (1+i)) = _ at good
  rw [← eq,List.foldl_map] at good
  exact good

theorem length_le (xs : List (List Bool)) : xs.length ≤ (encodeTuple xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [encodeTuple_cons,List.length_append,length_frameBits,List.length_cons]; omega

def before (n t : Nat) : Block :=
  if n < t then constant 1 else
    let w := n.log2+1
    seq (pair w (count n w) (constant t)) (lt w)

theorem before_bit (xs : List (List Bool)) (t : Nat) :
    (before (encodeTuple xs).length t).run (fun i => (encodeTuple xs).getD i false) 0 =
      decide (xs.length < t) := by
  let n := (encodeTuple xs).length
  let w := n.log2+1
  let x := fun i => (encodeTuple xs).getD i false
  have h := length_le xs
  by_cases ht : n < t
  · rw [before,ite_eq_left ht,decide_eq_true (Nat.lt_of_le_of_lt h ht)]
    rfl
  rw [before,ite_eq_right ht]
  have hw : n < 2^w := Nat.lt_log2_self
  have ha : xs.length < 2^w := Nat.lt_of_le_of_lt h hw
  have hb : t < 2^w := Nat.lt_of_le_of_lt (Nat.le_of_not_lt ht) hw
  let y := append w ((count n w).run x) (Nat.testBit t)
  change (lt w).run y 0 = _
  rw [lt_exact (BitVec.ofNat w xs.length) (BitVec.ofNat w t) y]
  · simp [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  · intro i
    simp only [y,append,i.isLt,↓reduceIte,BitVec.getLsbD,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha]
    exact count_bit xs w i i.isLt
  · intro i
    simp [y,append,show ¬ w+i.val<w by omega,BitVec.getLsbD,Nat.mod_eq_of_lt hb]

theorem before_work (n t : Nat) :
    (before n t).work = if n < t then 0 else
      n * (12+n.log2*9) + (10*(n.log2+1)+1) := by
  rw [before]
  split
  · rfl
  · let w := n.log2+1
    change (count n w).work + 0 + ((sub w).work + 1) = _
    rw [work,sub_work]
    simp [w, ← Nat.add_assoc]

end Frames

namespace Driver
variable {ops : Nat}

/-- Choose a whole phase according to the number of words in the transcript.
When the public width rules out the second phase, only the first circuit
is installed. Unused high bits must be zero on the
shorter branch, since the physical controller reads the entire word. -/
def padded (d : Driver) (n : Nat) : Block :=
  seq (d.logic n) (wires fun i => if i ≤ d.width n then .input i else .lit false)

def phases (t : Nat) (a b : Driver) : Driver where
  width n := max (a.width n) (b.width n)
  logic n :=
    if n < t then a.padded n else
    let w := max (a.width n) (b.width n)+1
    seq (pair 1 (Frames.before n t) (pair w (a.padded n) (b.padded n))) (mux w)

theorem phases_work (t : Nat) (a b : Driver) (n : Nat) :
    ((phases t a b).controller (ops := ops)).gates n =
      if n < t then (a.logic n).work else
      (Frames.before n t).work + ((a.logic n).work + (b.logic n).work) +
        (max (a.width n) (b.width n)+1)*4 := by
  rw [gates,phases]
  dsimp only
  split <;> rfl

theorem padded_bit {d : Driver} {h : List (List Bool)} {e : Event ops}
    (cert : d.Emits h e) (i : Nat) :
    (d.padded (encodeTuple h).length).run (fun j => (encodeTuple h).getD j false) i =
      (eventCode e).testBit i := by
  by_cases hi : i ≤ d.width (encodeTuple h).length
  · simp only [padded, run, evaluate,Function.comp_apply,hi,↓reduceIte,Pin.read]
    exact cert.2 _ (by omega)
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le cert.1
      (Nat.pow_le_pow_right (by decide) (by omega : d.width (encodeTuple h).length + 1 ≤ i)))]
    simp only [padded,run,evaluate,Function.comp_apply,hi,↓reduceIte,Pin.read]

theorem phases_emits {a b : Driver} {h : List (List Bool)} {e : Event ops}
    (t : Nat) (cert : (if h.length < t then a else b).Emits h e) :
    (phases t a b).Emits h e := by
  let n := (encodeTuple h).length
  let w := max (a.width n) (b.width n)+1
  let x := fun j => (encodeTuple h).getD j false
  constructor
  · apply Nat.lt_of_lt_of_le cert.1
    apply Nat.pow_le_pow_right (by decide)
    change (if h.length<t then a else b).width n + 1 ≤ w
    unfold w
    split <;> omega
  intro i hi
  change i < w at hi
  by_cases small : (encodeTuple h).length < t
  · have hsmall : h.length < t := Nat.lt_of_le_of_lt (Frames.length_le h) small
    rw [ite_eq_left hsmall] at cert
    simp only [phases,ite_eq_left small]
    exact padded_bit cert i
  simp only [phases,ite_eq_right small]
  let z := append 1 ((Frames.before n t).run x) (append w ((a.padded n).run x) ((b.padded n).run x))
  change (mux w).run z i = _
  rw [mux_bit z i hi]
  have tag : z 0 = decide (h.length < t) := Frames.before_bit h t
  rw [tag]
  by_cases ht : h.length < t
  · rw [ite_eq_left ht] at cert
    simpa [z,append,ht,show ¬ 1+i < 1 by omega,hi] using
      (show (a.padded n).run x i = _ from padded_bit cert i)
  · rw [ite_eq_right ht] at cert
    simpa [z,append,ht,show ¬ 1+w+i < 1 by omega,show 1+w+i-1=w+i by omega,
      show ¬ w+i<w by omega] using (show (b.padded n).run x i = _ from padded_bit cert i)

end Driver
end SigabaNeo.Circuit.Direct
