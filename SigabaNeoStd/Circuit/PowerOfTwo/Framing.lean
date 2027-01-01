import SigabaNeoStd.Circuit.PowerOfTwo.Component
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits

/-! # Reading framed lists of little-endian integers -/

namespace SigabaNeo.Circuit.PowerOfTwo

open Cslib Turing.MultiTapeTM

theorem unframeW_frame_append (x y : List Bool) : unframeW (frame x ++ y) = (x, y) := by
  induction x with
  | nil => simp [frame, unframeW]
  | cons b x ih =>
    have h : frame (b :: x) ++ y = true :: b :: (frame x ++ y) := by simp [frame]
    rw [h, unframeW, ih]

theorem unframeN_encList_append {α : Type*} (enc : α ↪ List Bool) (l : List α)
    (y : List Bool) : unframeN l.length (encList enc l ++ y) = l.map enc := by
  induction l with
  | nil => simp [unframeN]
  | cons a l ih =>
    simp only [List.length_cons, encList_cons, List.append_assoc, unframeN,
      unframeW_frame_append, ih, List.map_cons]

theorem unframeN_encList {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    unframeN l.length (encList enc l) = l.map enc := by
  simpa using unframeN_encList_append enc l []

theorem ofBitsLE_bits (v : ℕ) : ofBitsLE v.bits = v := by
  induction v using Nat.binaryRec' with
  | zero => simp [ofBitsLE]
  | bit b v h ih =>
    rw [Nat.bits_append_bit _ _ h]
    simp only [ofBitsLE, List.foldr_cons] at ih ⊢
    rw [ih, Nat.bit_val]
    ring

end SigabaNeo.Circuit.PowerOfTwo
