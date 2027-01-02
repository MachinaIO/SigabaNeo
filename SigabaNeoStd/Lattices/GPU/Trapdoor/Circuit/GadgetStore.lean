import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.GadgetState
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRoot

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.Columns
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Compiled Compiled.Gadget StreamDraw
variable {C : Context} {r : C.Input} {p : Plan} {s : Stage p} {j n : ℕ}
  {v : ℕ → ℕ} {t : WordTape} {a : State p C} {d : Digit} {y : Reply C}

def write (p : Plan) (w : Values p C) (k : ℕ) (x : U64 C) : Values p C :=
  Word.collectBlocks (fun j ↦ if j = k then x else block 64 w j) p.digits

theorem write_eq {w : Values p C} {x : U64 C} (hw : w.bits r = encoded p v)
    (k : ℕ) (hx : x.bits r = BitVec.ofNat 64 n) :
    (write p w k x).bits r = encoded p (Function.update v k n) := by
  apply collect_eq
  intro i hi
  rw [Function.update_apply]
  split
  · exact hx
  · exact block_eq hw _ hi

def save (p : Plan) (i : ℕ) (w : Values p C) (x : U64 C) :=
  if i = p.extras then w else write p w (config p i).place x

theorem save_eq {w : Values p C} {x : U64 C} (s : Stage p) (hw : w.bits r = encoded p v)
    (hx : x.bits r = BitVec.ofNat 64 n) :
    (save p s.i w x).bits r = encoded p (s.save n v) := by
  rw [save,Stage.save]
  split
  · exact hw
  · exact write_eq hw _ hx

def update (p : Plan) (i u : ℕ) (a : State p C) (y : Reply C) :=
  let x := current p a
  let z := digit y
  pack p (carry p i u x z) (lift p i x z (height p a)) (cursor y)
    (save p i (values p a) z) (coins p a)

theorem update_eq (h : s.Valid) (ha : a.bits r = state s j v t)
    (hy : y.bits r = answer (some d)) (hd : d.value < 2^64) :
    (update p s.i s.scale a y).bits r =
      state (s.next d.value) d.pos (s.save d.value v) t := by
  obtain ⟨b,z,_,m,w⟩ := unpack ha
  obtain ⟨e,f⟩ := Word.split_bits (m:=64) (n:=38)
    (Word.split_bits (m:=1) (n:=64+38) hy).2
  have val : (digit y).bits r = BitVec.ofNat 64 d.value := e
  have num : ((digit y).bits r).toNat = d.value := Word.scalar val hd
  have pos : (cursor y).bits r = BitVec.ofNat 38 d.pos := f
  simp only [update,pack,Word.bits_cat,carry_eq b h num,lift_eq b z h num,pos,save_eq s m val,
    w,state,Stage.next_row]

abbrev Output (p : Plan) (C : Context) := Word C (1+64*p.digits)
def output (p : Plan) (a : Option (ℕ → ℕ)) :=
  BitVec.ofNat 1 a.isSome.toNat ++ encoded p (a.getD (fun _ ↦ 0))

def blank (p : Plan) : Output p C :=
  (Word.constant 1 0).cat (Word.collectBlocks (fun _ ↦ Word.constant 64 0) p.digits)

theorem blank_eq (p : Plan) (r : C.Input) : (blank p).bits r = output p none := by
  rw [blank,Word.bits_cat,Word.bits_constant]
  apply congrArg (fun z ↦ BitVec.ofNat 1 0 ++ z)
  exact collect_eq _ _ _ (fun _ _ ↦ Word.bits_constant ..)

def publish (p : Plan) (a : State p C) : Output p C :=
  let z := ofWord (height p a)
  Word.choose (bounded p 128 z)
    ((Word.constant 1 1).cat (write p (values p a) 0 (z.low 64))) (blank p)

theorem publish_eq (ha : a.bits r = state s j v t) (h : s.height < 2^128) :
    (publish p a).bits r = output p (p.publish s.height v) := by
  obtain ⟨_,hz,_,hv,_⟩ := unpack ha
  have g : (bounded p 128 (ofWord (height p a))).test r = true ↔ p.fitsRoot s.height := by
    rw [bounded_eq,Word.scalar hz h];rfl
  rw [publish,Word.bits_choose,Plan.publish]
  by_cases ok : p.fitsRoot s.height
  · rw [ite_eq_left (g.mpr ok),ite_eq_left ok,Word.bits_cat,Word.bits_constant]
    have low : ((ofWord (height p a)).low 64).bits r = BitVec.ofNat 64 (s.height%2^64) := by
      rw [bits_low,Word.scalar hz h]
      apply BitVec.eq_of_toNat_eq; simp
    rw [write_eq hv _ low];rfl
  · rw [ite_eq_right (mt g.mp ok),ite_eq_right ok,blank_eq]

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Columns
