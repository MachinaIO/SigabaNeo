import SigabaNeoStd.Circuit.Direct.Matrix
import SigabaNeoStd.Circuit.Direct.Requests

/-! Routing and word conventions at the boundary of a direct block. -/
namespace SigabaNeo.Circuit.Direct
open Ops Block
set_option autoImplicit false

def stream (bs : List Bool) : Bus := fun i ↦ bs.getD i false

theorem stream_after {bs : List Bool} {j : Nat} (h : bs.length ≤ j) :
    stream bs j = false := by simp [stream,List.getD,List.getElem?_eq_none h]

theorem stream_append (a b : List Bool) : stream (a ++ b) = append a.length (stream a) (stream b) := by
  funext i
  by_cases h : i < a.length
  · simp [stream,List.getD,append,h,List.getElem?_append_left h]
  · simp [stream,List.getD,append,h,List.getElem?_append_right (Nat.le_of_not_lt h)]

theorem stream_drop (a : List Bool) (n i : Nat) : stream (a.drop n) i = stream a (n+i) := by
  simp [stream,List.getD]

theorem stream_take (a : List Bool) (n i : Nat) :
    stream (a.take n) i = if i < n then stream a i else false := by
  by_cases h : i < n <;> simp [stream,List.getD,h]

theorem append_left {α : Type} {a b : Nat → α} {w i : Nat} (hi : i < w) :
    append w a b i = a i := ite_eq_left hi

theorem append_right {α : Type} {a b : Nat → α} (w i : Nat) :
    append w a b (w+i) = b i := by simp [append]

theorem word_index {j i n w : Nat} (hj : j < n) (hi : i < w) : j*w+i < n*w := by
  have h := Nat.mul_le_mul_right w hj
  rw [Nat.succ_mul] at h
  omega

theorem by_word {w n : Nat} {P : Nat → Prop} (h : ∀ j < n, ∀ i < w, P (j*w+i)) :
    ∀ b < n*w, P b := by
  intro b hb
  have hw : 0 < w := Nat.pos_of_ne_zero (by intro e; rw [e,Nat.mul_zero] at hb; omega)
  have e := h (b/w) ((Nat.div_lt_iff_lt_mul hw).mpr hb) (b%w) (Nat.mod_lt _ hw)
  rwa [Nat.mul_comm, Nat.div_add_mod] at e

theorem chunk_read {w j i n : Nat} (x : List Bool) (hj : j < n) (hi : i < w) :
    ((chunks n w x).getD j 0).testBit i = stream x (j*w+(w-1-i)) := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp [hj]),Option.getD_some,
    getElem_chunks]
  let a := (x.drop (j*w)).take w
  let b := a ++ List.replicate (w-a.length) false
  have le : a.length ≤ w := by simp [a]
  have hl : b.length = w := by simp [b]; omega
  have e : Component.bitsBE w (ofBits b) = b := by simpa only [hl] using bitsBE_ofBits b
  have h := congrArg (fun ys ↦ stream ys (w-1-i)) e
  have he : stream (Component.bitsBE w (ofBits b)) (w-1-i) = (ofBits b).testBit i := by
    simp [Component.bitsBE,stream,List.getD,show w-1-i<w by omega,show w-1-(w-1-i)=i by omega]
  rw [he] at h
  change (ofBits b).testBit i = _
  rw [h,← stream_drop x (j*w)]
  have ht : stream a (w-1-i) = stream (x.drop (j*w)) (w-1-i) :=
    (stream_take _ _ _).trans (ite_eq_left (by omega))
  rw [← ht]
  unfold b
  rw [stream_append]
  by_cases hlt : w-1-i < a.length
  · exact append_left hlt
  rw [stream_after (Nat.le_of_not_lt hlt),append,ite_eq_right hlt]
  simp [stream,List.getD,List.getElem?_replicate]
  split <;> rfl

theorem unchunk_read {w j i : Nat} (xs : List Nat) (hj : j < xs.length) (hi : i < w) :
    stream (unchunk w xs) (j*w+i) = (xs.getD j 0).testBit (w-1-i) := by
  rw [← stream_drop,drop_unchunk,List.drop_eq_getElem_cons hj]
  simp only [unchunk,List.flatMap_cons,stream_append,length_bitsBE,append_left hi]
  simp [Component.bitsBE,stream,List.getD,hi,hj]

theorem wordOne (n : Nat) (bs : List Bool) (i : Nat) (hi : i < n) :
    (chunks n 1 bs).getD i 0 = (stream bs i).toNat := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp [hi]),Option.getD_some,
    getElem_chunks,Nat.mul_one]
  change _ = (stream bs (i+0)).toNat
  rw [← stream_drop]
  cases bs.drop i with
  | nil => rfl
  | cons b l => cases b <;> rfl

namespace Block

theorem seq_run (a b : Block) (x : Bus) : (seq a b).run x = b.run (a.run x) := rfl
theorem pair_run (w : Nat) (a b : Block) (x : Bus) :
    (pair w a b).run x = append w (a.run x) (b.run x) := rfl
theorem wire_run (j : Nat) (x : Bus) : (wire j).run x = fun i ↦ x (j+i) := rfl
theorem wire_id (x : Bus) : (wire 0).run x = x := by funext i; simp [wire_run]
theorem wires_run (r : Route) (x : Bus) : (wires r).run x = Pin.read x ∘ r := rfl
theorem via_run (r : Route) (a : Block) (x : Bus) :
    (via r a).run x = a.run (Pin.read x ∘ r) := rfl
theorem constant_run (n : Nat) (x : Bus) : (constant n).run x = n.testBit := rfl
theorem binary_run (w : Nat) (f a b : Block) (x : Bus) :
    (binary w f a b).run x = f.run (append w (a.run x) (b.run x)) := rfl

theorem reverse_at {i w : Nat} (x : Bus) (j : Nat) (hi : i < w) :
    (reverseWords w).run x (j*w+i) = x (j*w+(w-1-i)) := by
  have d : (j*w+i)/w = j := by
    rw [Nat.mul_comm j w,Nat.mul_add_div (by omega : 0 < w),Nat.div_eq_of_lt hi,Nat.add_zero]
  have m : (j*w+i)%w = i := by rw [Nat.mul_comm j w,Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
  simp [reverseWords,wires_run,d,m,Pin.read]

theorem reverse_read {n w : Nat} {x : Bus} {xs : List Nat} (len : xs.length = n)
    (h : ∀ j < n, ∀ i < w, x (j*w+i) = (xs.getD j 0).testBit i) :
    ∀ b < n*w, (reverseWords w).run x b = stream (unchunk w xs) b := by
  subst n
  apply by_word
  intro j hj i hi
  rw [reverse_at x j hi,unchunk_read xs hj hi,h j hj _ (by omega)]

theorem frame_read {n : Nat} {x : Bus} {xs : List Bool} (len : xs.length = n)
    (h : ∀ i < n, x i = stream xs i) :
    ∀ b < 2*n+1, (frame n).run x b = stream (frameBits xs) b := by
  subst n
  intro i hi
  rw [frame,wires_run,Function.comp_apply]
  by_cases he : i%2 = 0
  · have tag := frame_tag xs (i/2) (by omega)
    rw [show 2*(i/2) = i by omega] at tag
    unfold stream
    rw [tag]
    by_cases ht : i ≥ 2*xs.length
    · simp [ht,Pin.read,show ¬ i/2 < xs.length by omega]
    · simp [ht,he,Pin.read,show i/2 < xs.length by omega]
  · rw [ite_eq_right (by omega : ¬ i ≥ 2*xs.length),ite_eq_right he,Pin.read,h _ (by omega)]
    have e := frame_get xs (i/2)
    rw [encodeTuple_cons,encodeTuple_nil,List.append_nil,show 2*(i/2)+1=i by omega] at e
    exact e.symm

end Block

theorem encoded_append (x y : List (List Bool)) :
    encodeTuple (x ++ y) = encodeTuple x ++ encodeTuple y := by
  induction x with
  | nil => rfl
  | cons a x ih => simp only [List.cons_append,encodeTuple_cons,ih,List.append_assoc]

end SigabaNeo.Circuit.Direct
