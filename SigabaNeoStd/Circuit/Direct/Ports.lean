import SigabaNeoStd.Circuit.Direct.Terminal
namespace SigabaNeo.Circuit.Direct
open Ops
set_option autoImplicit false

theorem chunk_bit {xs : List Bool} {w j i n : Nat} (hj : j < n) (hi : i < w)
    (h : n*w ≤ xs.length) :
    ((chunks n w xs).getD j 0).testBit i = xs.getD (j*w+(w-1-i)) false := by
  have he := Nat.mul_le_mul_right w hj
  rw [Nat.succ_mul] at he
  let l := (xs.drop (j*w)).take w
  have hl : l.length = w := by simp [l];omega
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp [hj]),Option.getD_some,
    getElem_chunks]
  change (ofBits (l ++ List.replicate (w-l.length) false)).testBit i = _
  rw [hl,Nat.sub_self,List.replicate_zero,List.append_nil]
  have e : Component.bitsBE w (ofBits l) = l := by simpa only [hl] using bitsBE_ofBits l
  have b := congrArg (fun ys => ys.getD (w-1-i) false) e
  simpa [Component.bitsBE,l,List.getD,show w-1-i < w by omega,
    show j*w+(w-1-i)<xs.length by omega,show w-1-(w-1-i) = i by omega] using b

theorem frame_get (x : List Bool) (j : Nat) :
    (encodeTuple [x]).getD (2*j+1) false = x.getD j false := by
  rw [encodeTuple_cons,encodeTuple_nil,List.append_nil]
  by_cases h : j < x.length
  · simp [List.getD,frameBits_getElem_odd x j h,h]
  · simp [List.getD, List.getElem?_eq_none (show (frameBits x).length ≤ 2*j+1 by simp;omega),
      List.getElem?_eq_none (show x.length ≤ j by omega)]

end SigabaNeo.Circuit.Direct
