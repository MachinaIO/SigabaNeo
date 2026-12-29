import SigabaNeoStd.Circuit.Direct.Unframe
import SigabaNeoStd.Circuit.Direct.Draws

/-! A fixed suffix of the framed transcript gives the coin stream. -/
namespace SigabaNeo.Circuit.Direct
open Block Ops
set_option autoImplicit false

theorem coin_inj : Function.Injective coinValue := by
  intro i j h
  exact Fin.ext (congrArg Fin.val ((Fintype.equivFin Bool).symm.injective h))

theorem coin_bit (i : Fin 2) : coinValue i = (coinValue 0 ^^ i.val.testBit 0) := by
  have h : coinValue 0 ≠ coinValue 1 := fun e => absurd (coin_inj e) (by decide)
  fin_cases i
  · change coinValue 0 = (coinValue 0 ^^ false)
    simp
  · change coinValue 1 = (coinValue 0 ^^ true)
    cases h0 : coinValue 0 <;> cases h1 : coinValue 1 <;> simp_all

private theorem coin_cons (a : Fin 2) (rs : List (Fin 2)) :
    encodeTuple (coinFrames (a :: rs)) =
      true :: a.val.testBit 0 :: false :: encodeTuple (coinFrames rs) := by
  fin_cases a <;> rfl

theorem coin_length (rs : List (Fin 2)) :
    (encodeTuple (coinFrames rs)).length = 3*rs.length := by
  induction rs with
  | nil => rfl
  | cons a rs ih => rw [coin_cons]; simp [ih]; omega

theorem coin_at (rs : List (Fin 2)) (i : Nat) (hi : i < rs.length) :
    (encodeTuple (coinFrames rs)).getD (3*i+1) false = rs[i].val.testBit 0 := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons a rs ih =>
    rw [coin_cons]
    cases i with
    | zero => rfl
    | succ i =>
      rw [show 3*(i+1)+1 = 3*i+1+3 by omega]
      exact ih i (by simpa using hi)

/-- The public orientation of the two-element enumeration is separate
from the bits returned by the sampling interface. -/
def suffix (flip : Bool) (k n : Nat) : Block :=
  let r := fun i => Pin.input (n-3*k+(3*i+1))
  if flip then batch k 1 (fun i _ => r i) nand else wires r

theorem suffix_at (x : Bus) (rs : List (Fin 2)) (k n i : Nat) (hr : rs.length = k)
    (hi : i < k) (h : x (n-3*k+(3*i+1)) = stream (encodeTuple (coinFrames rs)) (3*i+1)) :
    (suffix (coinValue 0) k n).run x i = stream (rs.map coinValue) i := by
  subst k
  unfold stream at h ⊢
  rw [coin_at rs i hi] at h
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp [hi]),Option.getD_some,
    List.getElem_map,coin_bit rs[i]]
  cases f : coinValue 0 <;>
    simp [suffix,run,evaluate,Pin.read,hi,Array.getElem?_ofFn,h]

theorem suffix_bit (xs : List (List Bool)) (rs : List (Fin 2)) (k i : Nat) (hr : rs.length = k) (hi : i < k) :
    let bs := encodeTuple (xs ++ coinFrames rs)
    (suffix (coinValue 0) k bs.length).run (fun j => bs.getD j false) i =
      (rs.map coinValue).getD i false := by
  apply suffix_at _ rs k _ i hr hi
  change stream _ _ = _
  rw [encoded_append,List.length_append,coin_length,hr,Nat.add_sub_cancel,stream_append,append_right]

/-- Read at most n bits, then pad with zeros even if other ports follow. -/
def window (offset n : Nat) := wires (append n (pins offset) (literal 0))

theorem window_at {offset n : Nat} (x : Bus) (i : Nat) (hi : i < n) :
    (window offset n).run x i = x (offset+i) := by
  simp only [window,wires_run,Function.comp_apply,append_left hi,pins,Pin.read]

theorem window_read {offset n : Nat} {x : Bus} {bs : List Bool} (hb : bs.length ≤ n)
    (h : ∀ i < n, x (offset+i) = stream bs i) :
    (window offset n).run x = stream bs := by
  funext i
  by_cases hi : i < n
  · exact (window_at x i hi).trans (h _ hi)
  · simp [window,wires_run,append,hi,literal,Pin.read,stream_after (by omega : bs.length ≤ i)]

theorem first_frame (x y : List Bool) {n : Nat} (hn : 2*x.length+1+y.length ≤ n)
    (z : Bus) (h : ∀ i < n, z i = stream (frameBits x ++ y) i) :
    (seq (unframe n) (window 0 n)).run z = stream x ∧
    (seq (unframe n) (window n n)).run z = stream y := by
  have e := unframe_bits x y z hn h
  simp only [seq_run]
  exact ⟨window_read (by omega) (by simpa using e.1),window_read (by omega) e.2⟩

theorem prefix_window (xs ys : List Bool) :
    (window 0 xs.length).run (stream (xs ++ ys)) = stream xs := by
  apply window_read (by omega)
  intro i hi
  rw [Nat.zero_add,stream_append,append_left hi]

end SigabaNeo.Circuit.Direct
