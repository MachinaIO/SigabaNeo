import SigabaNeoStd.Circuit.Direct.Frames
import SigabaNeoStd.Lattices.PKE.Regev.DirectProtocol

/-! Direct control circuits for the two randomized Regev programs. Each
driver takes a terminal circuit. The only remaining hypothesis concerns
the returned word after all replies have arrived. -/
namespace SigabaNeo.Lattices.PKE.Regev
open SigabaNeo.Circuit SigabaNeo.Circuit.Direct Circuit.Ops Direct.Block
open Regev.Math (dim width rows noise)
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

private theorem coin_cons (a : Fin 2) (rs : Replies) :
    encodeTuple (coinFrames (a :: rs)) =
      true :: a.val.testBit 0 :: false :: encodeTuple (coinFrames rs) := by
  fin_cases a <;> rfl

theorem coin_length (rs : Replies) :
    (encodeTuple (coinFrames rs)).length = 3*rs.length := by
  induction rs with
  | nil => rfl
  | cons a rs ih => rw [coin_cons]; simp [ih]; omega

theorem coin_at (rs : Replies) (i : Nat) (hi : i < rs.length) :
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

theorem suffix_bit (x : List Bool) (rs : Replies) (k i : Nat) (hr : rs.length = k) (hi : i < k) :
    let bs := encodeTuple ([x] ++ coinFrames rs)
    (suffix (coinValue 0) k bs.length).run (fun j => bs.getD j false) i =
      (rs.map coinValue).getD i false := by
  subst k
  let bs := encodeTuple ([x] ++ coinFrames rs)
  have h : bs.getD (bs.length - 3*rs.length+(3*i+1)) false = rs[i].val.testBit 0 := by
    unfold bs
    rw [List.singleton_append,encodeTuple_cons,List.length_append,coin_length,
        Nat.add_sub_cancel,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left]
    exact coin_at rs i hi
  change (suffix (coinValue 0) rs.length bs.length).run (fun j => bs.getD j false) i = _
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp [hi]),Option.getD_some,
    List.getElem_map,coin_bit rs[i]]
  rw [List.getD_eq_getElem?_getD] at h
  cases f : coinValue 0 <;>
    simp [suffix,run,evaluate,Pin.read,hi,Array.getElem?_ofFn,h]

def keyRequest (flip : Bool) (k : Nat) : Driver := request (0 : Fin 2) k (suffix flip k)

theorem keyRequest_emits (x : List Bool) (r : Replies) (k : Nat) (hr : r.length = k) :
    (keyRequest (coinValue 0) k).Emits ([x] ++ coinFrames r)
      (.inr (.inr (0,r.map coinValue)) : Event 2) :=
  request_emits _ _ _ _ _ (by simp [hr]) (fun i hi => suffix_bit x r k i hr hi)

def encPhases (k : Nat) (out : Driver) : Driver :=
  Driver.phases 2 (encRequest k) (Driver.phases (2+rows k) (draw 1) out)

theorem enc_phases_correct (k : Nat) (out : Driver)
    (finish : ∀ x y (rs : Replies), rs.length = rows k →
      out.Emits ([x,y] ++ coinFrames rs) (.inl (encOutput k x y (rs.map coinValue)) : Event 2)) :
    (encPhases k out).controller.Implements (prog k "Enc") := by
  apply enc_from_phases
  · intro x
    refine Eq.trans ?_ (encRequest_emits k x).read.symm
    apply Driver.Emits.read
    apply Driver.phases_emits
    exact encRequest_emits k x
  · intro x y rs hr
    apply Driver.phases_emits
    rw [ite_eq_right (by simp)]
    apply Driver.phases_emits
    rw [ite_eq_left (by simp [coinFrames];omega)]
    exact draw_emits _ _
  · intro x y rs hr
    apply Driver.phases_emits
    rw [ite_eq_right (by simp)]
    apply Driver.phases_emits
    rw [ite_eq_right (by simp [coinFrames];omega)]
    exact finish x y rs hr

def keyPhases (flip : Bool) (k : Nat) (out : Driver) : Driver :=
  Driver.phases (1+k) (draw 1) <|
  Driver.phases (2+k) (keyRequest flip k) <|
  Driver.phases (2+k+dim k*width k+rows k*(noise k+noise k)) (draw 1) out

theorem key_phases_correct (k : Nat) (out : Driver)
    (finish : ∀ x (r : Replies) y (s e : Replies), r.length = k → s.length = dim k * width k →
      e.length = rows k * (noise k + noise k) →
      out.Emits (((([x] ++ coinFrames r) ++ [y]) ++ coinFrames s) ++ coinFrames e)
        (.inl (keyOutput k (r.map coinValue) y (s.map coinValue) (e.map coinValue)) : Event 2)) :
    (keyPhases (coinValue 0) k out).controller.Implements (prog k "KeyGen") := by
  apply key_from_phases
  · intro x r hr
    apply Driver.phases_emits
    rw [ite_eq_left (by simp [coinFrames];omega)]
    exact draw_emits _ _
  · intro x r hr
    apply Driver.phases_emits
    rw [ite_eq_right (by simp [coinFrames];omega)]
    apply Driver.phases_emits
    rw [ite_eq_left (by simp [coinFrames];omega)]
    exact keyRequest_emits x r k hr
  · intro x r y hr s hs
    apply Driver.phases_emits
    rw [ite_eq_right (by simp [coinFrames,hr];omega)]
    apply Driver.phases_emits
    rw [ite_eq_right (by simp [coinFrames,hr];omega)]
    apply Driver.phases_emits
    rw [ite_eq_left (by simp [coinFrames,hr];omega)]
    exact draw_emits _ _
  · intro x r y s hr hs e he
    apply Driver.phases_emits
    rw [ite_eq_right (by simp [coinFrames,hr];omega)]
    apply Driver.phases_emits
    rw [ite_eq_right (by simp [coinFrames,hr];omega)]
    apply Driver.phases_emits
    rw [ite_eq_left (by simp [coinFrames,hr,hs];omega)]
    exact draw_emits _ _
  · intro x r y s e hr hs he
    apply Driver.phases_emits
    rw [ite_eq_right (by simp [coinFrames,hr];omega)]
    apply Driver.phases_emits
    rw [ite_eq_right (by simp [coinFrames,hr];omega)]
    apply Driver.phases_emits
    rw [ite_eq_right (by simp [coinFrames,hr,hs,he];omega)]
    exact finish x r y s e hr hs he

end SigabaNeo.Lattices.PKE.Regev
