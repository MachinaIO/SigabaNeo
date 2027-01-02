import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.DrawScan
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Correction
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDraw

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.StreamDraw
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Compiled Compiled.Gadget
set_option exponentiation.threshold 512
variable {C : Context} {r : C.Input} {p : Plan} {s : Stage p} {t : WordTape} {j : ℕ}

def numerator (p : Plan) (i : ℕ) (v : U64 C) (z : Word C 128) : Word C 128 :=
  if i < p.extras then .constant _ 0
  else if i = p.extras then ((lit (2^128)).sub (ofWord v)).low 128 else z

theorem numerator_eq {v : U64 C} {z : Word C 128}
    (hv : (v.bits r).toNat = s.v) (hz : (z.bits r).toNat = s.height) :
    ((numerator p s.i v z).bits r).toNat = s.numerator := by
  simp only [numerator,Stage.numerator]
  split_ifs
  · rw [Word.bits_constant];rfl
  · rw [bits_low,BitVec.toNat_ofNat,read_sub,read_lit,read_ofWord,hv]
  · exact hz

def decode (p : Plan) (i : ℕ) (w : Buffer p C) (k : Word C 38)
    (x : Estimate.Seed C) : Reply C :=
    let y := w
    let pos := k
    let valid := (Word.upper 1 256 x).asFlag
    let arg := Word.lower 1 256 x
    let q := Word.upper 64 192 arg
    let u := ofWord (Word.lower 64 192 arg)
    Word.choose (valid.and (u.lt (lit (config p i).divisor)))
      (scan p i p.limit 0 ((q.cat (u.low 128)).cat y) pos) (.constant _ 0)

private theorem mod128 (n : ℕ) : BitVec.ofNat 128 (n%2^128) = BitVec.ofNat 128 n := by
  apply BitVec.eq_of_toNat_eq; simp

theorem proposal_arg (s : Stage p) (t : WordTape) (m n : ℕ) :
    argument (s.proposal t m n) =
      (BitVec.ofNat 64 m ++ BitVec.ofNat 128 n) ++ contents p s.row t := by
  simp only [argument,Stage.proposal,mod128]

theorem decode_eq {w : Buffer p C} {k : Word C 38} {x : Estimate.Seed C}
    (h : s.Valid) (hw : w.bits r = contents p s.row t) (hk : (k.bits r).toNat = j)
    (e : x.bits r = Estimate.seedCode s) :
    (decode p s.i w k x).bits r = answer (s.digit t j) := by
  rw [decode,Word.bits_choose,Flag.test_and,Stage.digit]
  unfold Estimate.seedCode at e
  by_cases bad : s.outside = true
  · rw [ite_eq_left bad] at e
    rw [ite_eq_left bad,Word.asFlag_eq (v:=false) (show (Word.upper 1 256 x).bits r = BitVec.ofNat 1 0 by
      rw [Word.upper,Word.bits_slice,e];rfl),Bool.false_and,ite_eq_right (by decide),
      Word.bits_constant];rfl
  rw [ite_eq_right bad] at e ⊢
  obtain ⟨ok,arg⟩ := Word.split_bits (m:=1) (n:=256) e
  obtain ⟨q,u⟩ := Word.split_bits (m:=64) (n:=192) arg
  have eu := Word.scalar u s.corrected_lt.2
  rw [Word.asFlag_eq (v:=true) ok,Bool.true_and,test_lt,eu,read_lit,
    show (config p s.i).divisor = s.divisor from rfl]
  by_cases invalid : s.divisor ≤ s.corrected.2
  · rw [decide_eq_false (not_lt.mpr invalid),ite_eq_right (by decide),ite_eq_left invalid,
      Word.bits_constant];rfl
  rw [decide_eq_true (lt_of_not_ge invalid),ite_eq_left rfl,ite_eq_right invalid]
  have g : (s.draw t).Valid := h.draw t
  refine draw_eq g ?_ hk
  rw [Word.bits_cat,Word.bits_cat,q,bits_low,eu,hw,Stage.draw,proposal_arg]

def sample (p : Plan) (i : ℕ) (w : Buffer p C) (k : Word C 38)
    (c : Word C 128) : Reply C :=
  (Estimate.seed (config p i).factor (config p i).divisor c).shareThree w k fun x y pos ↦
    decode p i y pos x

theorem sample_digit {w : Buffer p C} {k : Word C 38} {c : Word C 128}
    (h : s.Valid) (hw : w.bits r = contents p s.row t) (hk : (k.bits r).toNat = j)
    (hc : (c.bits r).toNat = s.numerator) :
    (sample p s.i w k c).bits r = answer (s.digit t j) := by
  unfold sample
  apply Word.shareThree_eq
  intro D d x y pos hx hy hp
  rw [show (config p s.i).factor = s.factor from rfl,
    show (config p s.i).divisor = s.divisor from rfl,Estimate.seed_eq h hc] at hx
  exact decode_eq h (hy.trans hw) (by rw [hp,hk]) hx

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.StreamDraw
