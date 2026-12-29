import PE.ExpLUT.Direct.FieldAdvance

/-! Correctness of the length-bounded scan, including zero-width length ports. -/
namespace AdvancedCryptography.ExpLUT.Arch.NAND
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Frames
open FieldSpec


variable {j w v n i l : Nat} {s : State} {x y : Bus} {b : Bool} {bs : List Bool}

private theorem step (h : Registers w x s) (ht : s.p.t < 2^w) (h0 : j=0 → s.first=0)
    (hb : x (2+3*w) = b) (hi : i < 2^w) (hl : l < 2^w)
    (xi : Holds x (2+3*w+1) w i) (xl : Holds x (2+3*w+1+w) w l) :
    Registers w ((fieldStep w j).run x) (move j i s (decide (i<l)) b) := by
  let d := 2+3*w
  let a := binary w (lt w) (wire (d+1)) (wire (d+1+w))
  let y := append 1 (a.run x) x
  let z := append 1 ((band (wire 0) (inv (wire 1))).run y) y
  let u := append 1 ((band (wire 0) (inv (wire (2+d)))).run z) z
  have active : y 0 = decide (i<l) := by
    rw [show y 0 = a.run x 0 from append_left (by decide : 0<1),show a =
      binary w (lt w) (wire (d+1)) (wire (d+1+w)) from rfl,binary_run]
    apply lt_bit _ hi hl
    · intro t ht
      rw [append_left ht,wire_at,xi t ht]
    · intro t ht
      rw [append_right,wire_at,xl t ht]
  have ty : y 1 = s.p.d := (append_right 1 0).trans h.data
  have tagged : z 0 = tag s (decide (i<l)) := by
    simp only [z,append_left (by decide : 0<1),band_bit,inv_bit,wire_at,
      Nat.add_zero,active,ty,tag]
  have tail (k : Nat) : z (2+k) = x k := by
    rw [show 2+k=1+(1+k) by omega]
    exact (append_right 1 (1+k)).trans (append_right 1 k)
  have orig (k : Nat) : u (3+k) = x k := by
    rw [show 3+k=1+(2+k) by omega]
    exact (append_right 1 (2+k)).trans (tail k)
  rw [fieldStep,bind_run,bind_run,bind_run]
  refine advance (x:=u) ?_ ht h0
  constructor
  · simp only [u,append_left (by decide : 0<1),band_bit,inv_bit,wire_at,
      Nat.add_zero,tagged,tail,hb,close,d]
  · exact (append_right 1 0).trans tagged
  · exact (append_right 1 1).trans ((append_right 1 0).trans active)
  · exact (orig 0).trans h.data
  · exact (orig 1).trans h.opened
  · intro t ht
    rw [show 5+t=3+(2+t) by omega,orig,h.count t ht]
  · intro t ht
    rw [show 5+w+t=3+(2+w+t) by omega,orig,h.first t ht]
  · intro t ht
    rw [show 5+2*w+t=3+(2+2*w+t) by omega,orig,h.last t ht]
  · rw [show 5+3*w=3+(2+3*w) by omega,orig,hb]
  · intro t ht
    rw [show 5+3*w+1+t=3+(2+3*w+1+t) by omega,orig,xi t ht]

theorem carry (h : Registers w y s) (x : Bus) : Registers w (append (2+3*w) y x) s := by
  constructor
  · rw [append_left (by omega : 0<2+3*w),h.data]
  · rw [append_left (by omega : 1<2+3*w),h.opened]
  · intro t ht;rw [append_left (by omega : 2+t<2+3*w),h.count t ht]
  · intro t ht;rw [append_left (by omega : 2+w+t<2+3*w),h.first t ht]
  · intro t ht;rw [append_left (by omega : 2+2*w+t<2+3*w),h.last t ht]

theorem scan_correct (j : Nat) (hn : n < 2^w) (hv : v ≤ w) (hl : l < 2^v)
    (len : bs.length=n) (h : ∀ t < n, x t = stream bs t) (hx : Holds x n v l) :
    Registers w ((fieldScan n v w j).run x) (state j (bs.take l)) := by
  let r := fun i => append 1 (pins i) (append w (literal i) (append v (pins n) (literal 0)))
  let P := fun t y => Registers w y (state j ((bs.take t).take l))
  have base : P 0 ((constant 0).run x) := by
    simp only [P,List.take_zero,List.take_nil,state_nil,constant_run]
    constructor <;> simp [start,Holds]
  have ind (i : Nat) (hi : i<n) (y : Bus) (hreg : P i y) :
      P (i+1) ((fieldStep w j).run (append (2+3*w) y (Pin.read x ∘ r i))) := by
    let z := append (2+3*w) y (Pin.read x ∘ r i)
    let s := state j ((bs.take i).take l)
    have good := state_good j ((bs.take i).take l)
    have ht : s.p.t < 2^w := by
      apply Nat.lt_of_le_of_lt good.count
      simp only [List.length_take]
      omega
    have hb : z (2+3*w) = stream bs i := by
      simpa [z,r,append,pins,Pin.read] using h i hi
    have xi : Holds z (2+3*w+1) w i := by
      intro t ht
      rw [show 2+3*w+1+t = 2+3*w+(1+t) by omega]
      simp only [z,r,append_right,Function.comp_apply,append_left ht,literal,Pin.read]
    have xl : Holds z (2+3*w+1+w) w l := by
      intro t _
      rw [show 2+3*w+1+w+t = 2+3*w+(1+(w+t)) by omega]
      simp only [z,r,append_right,Function.comp_apply]
      by_cases hv' : t < v
      · rw [append_left hv',show Pin.read x (pins n t) = x (n+t) from rfl,hx t hv']
      · have hz : l < 2^t := Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) (by omega))
        simp [append,hv',literal,Pin.read,Nat.testBit_lt_two_pow hz]
    have hl' := Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) hv)
    have hh := step (carry hreg _) ht good.zero hb (hi.trans hn) hl' xi xl
    have he : state j ((bs.take (i+1)).take l) = move j i s (decide (i<l)) (stream bs i) := by
      by_cases hil : i < l
      · have hib : i < bs.length := by omega
        simp only [s,move,hil,decide_true,ite_true,List.take_take,
          Nat.min_eq_right (by omega : i+1 ≤ l),Nat.min_eq_right hil.le]
        rw [List.take_succ_eq_append_getElem hib,state_snoc,List.length_take,Nat.min_eq_left hib.le]
        simp [stream,List.getD,hib]
      · simp only [s,move,decide_eq_false hil,Bool.false_eq_true,ite_false,List.take_take]
        simp [Nat.min_eq_left (by omega : l ≤ i),Nat.min_eq_left (by omega : l ≤ i+1)]
    unfold P
    rw [he]
    exact hh
  have out := fold_invariant n (2+3*w) (constant 0) r (fieldStep w j) x P base ind
  unfold P at out
  rw [List.take_of_length_le len.le] at out
  exact out

end Frames

end AdvancedCryptography.ExpLUT.Arch.NAND
