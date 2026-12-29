import SigabaNeoStd.Lattices.PKE.Regev.DirectRun
import SigabaNeoStd.Circuit.Direct.Ports

/-! Direct decryption and its closed interaction certificate. The input
can have any length and need not be a valid tuple. -/
namespace SigabaNeo.Lattices.PKE.Regev
open SigabaNeo.Circuit.Direct SigabaNeo.Circuit.Ops
open Regev.Math (dim width)
set_option autoImplicit false

/-- Strip both frames by wiring, reverse within a word and pad a short input. -/
def decPins (base w : Nat) : Route := fun j =>
  .input (2*(base+2*(j/w*w+(w-1-j%w)))+1)

def decBus (k : Nat) : Route :=
  let size := dim k * width k
  append size (decPins (2*k+2) (width k)) (decPins (2*k+2*size+3) (width k))

def decBlock (k : Nat) :=
  Block.seq (Block.via (decBus k) (Block.decrypt (dim k) (width k))) (Block.frame 1)

def decDriver (k : Nat) := terminal 3 (fun _ => decBlock k)

def history (x : List Bool) : Bus := fun i => (encodeTuple [x]).getD i false

theorem decPins_bit (x : List Bool) (base w j i : Nat) (hi : i < w) :
    Pin.read (history x) (decPins base w (j*w+i)) =
      x.getD (base+2*(j*w+(w-1-i))) false := by
  have d : (j*w+i)/w = j := by
    rw [Nat.mul_comm j w,Nat.mul_add_div (by omega : 0 < w),Nat.div_eq_of_lt hi,Nat.add_zero]
  have m : (j*w+i)%w = i := by rw [Nat.mul_comm j w,Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
  simp only [decPins, d, m, Pin.read,history,frame_get]

theorem dec_value (k : Nat) (x : List Bool) :
    (Block.decrypt (dim k) (width k)).run (Pin.read (history x) ∘ decBus k) 0 =
      decObservation k x := by
  let n := dim k
  let w := width k
  let base := 2*k+2*(n*w)+3
  let sk := extractBits x (2*k+2) (n*w)
  let ct := extractBits x base (n*w+w)
  let s := chunks n w sk
  let u := chunks n w (ct.take (n*w))
  let vs := chunks 1 w ((ct.drop (n*w)).take w)
  have hv : vs.headD 0 < 2^w := by
    rw [List.headD_eq_getD,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp [vs]),Option.getD_some]
    exact lt_of_mem_chunks (List.getElem_mem _)
  have lt (j i : Nat) (hj : j < n) (hi : i < w) : j*w+(w-1-i) < n*w ∧ j*w+i < n*w := by
    have he := Nat.mul_le_mul_right w hj
    rw [Nat.succ_mul] at he
    omega
  have e := Block.decrypt_bit (n := n) (w := w) (fun j => s.getD j 0)
    (fun j => u.getD j 0) (vs.headD 0) (Pin.read (history x) ∘ decBus k)
  apply e _ _ _ hv
  · intro j hj i hi
    unfold s
    rw [chunk_bit hj hi (by simp [sk])]
    change Pin.read _ (append (n*w) (decPins _ w) (decPins _ w) (j*w+i)) = _
    rw [append,ite_eq_left (lt j i hj hi).2,decPins_bit x _ _ _ _ hi]
    simp [sk,extractBits,List.getD,(lt j i hj hi).1]
  · intro j hj i hi
    unfold u
    rw [chunk_bit hj hi (by simp [ct])]
    change Pin.read _ (append (n*w) (decPins _ w) (decPins base w) ((n+j)*w+i)) = _
    rw [Nat.add_mul,Nat.add_assoc,append,ite_eq_right (by omega),Nat.add_sub_cancel_left,
      decPins_bit x _ _ _ _ hi]
    have h := (lt j i hj hi).1
    simp [ct,extractBits,List.getD,h]
  · intro i hi
    rw [List.headD_eq_getD]
    unfold vs
    rw [chunk_bit (by decide : 0 < 1) hi (by simp [ct])]
    change Pin.read _ (append (n*w) (decPins _ w) (decPins base w) (2*n*w+i)) = _
    rw [show 2*n*w+i = n*w+(n*w+i) by rw [Nat.mul_assoc, Nat.two_mul, Nat.add_assoc],append,ite_eq_right (by omega),
      Nat.add_sub_cancel_left,decPins_bit x base w n i hi]
    simp [ct,extractBits,List.getD,show w-1-i<w by omega]

theorem decDriver_correct (k : Nat) : (decDriver k).controller.Implements (prog k "Dec") := by
  intro x
  rw [dec_all]
  apply terminal_done 3 (fun _ => decBlock k) [x] [true,decObservation k x,false] rfl
  intro i hi
  have v := dec_value k x
  interval_cases i
  · rfl
  · exact v
  · rfl

theorem decDriver_gates (k n : Nat) :
    ((decDriver k).controller (ops := 2)).gates n =
      (Block.decrypt (dim k) (width k)).work := by
  rw [decDriver, terminal_gates]
  change 0 + (Block.decrypt (dim k) (width k)).work + 0 = _
  omega

end SigabaNeo.Lattices.PKE.Regev
