import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Recovery
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Reduction
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Batch
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.KeyStats

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.Gram
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Store PtxSym Compiled Compiled.Sum
variable {C : Context} {u : Buffers}
variable (s : Shape)

/-- One increment on the diagonal for each stored limb. -/
def diagonal (x : Ram C) (i : ℕ) :=
  let a := x.array 6 (s.gram 0) 4 i
  let last := if i/s.n/s.width/s.width = 0 then Shape.main-1 else Shape.aux-1
  mux (a.eq (lit last)) (lit 0) ((a.add (lit 1)).clip 32)

def identity (u : Buffers) : Kernel u (Key.identity s u) where
  gates _ z :=
    let x := wires u z
    x.storeArray u 6 (s.gram 0) 4 (Identity.diagonal s) (diagonal s x)
  correct _ z r := by
    let x := wires u z
    rw [Ram.storeArray_eq _ _ _ _ 4 _ _ (by decide)]
    apply save_eq
    have e := Ram.paint_eq (Ram.memory x r) 6 (s.gram 0) 4 (Identity.diagonal s) (diagonal s x)
    simp only [diagonal,read_mux,NatWire.test_eq,read_clip,read_add,read_lit,
      Ram.read_array,decide_eq_true_eq,x,read_wires] at e
    exact e

def value (x : Ram C) (i : ℕ) :=
  let b := x.array 6 (s.gram 1) 4 i
  if s.wideGram then Scratch.recover (x.array 6 (s.gram 0) 4 i) b
  else Scratch.centered b

abbrev plane (B : Bank) (z : ℕ) := Bank.array B 6 (s.gram z) 4

@[simp] theorem value_eq (x : Ram C) (r : C.Input) (i : ℕ) :
    (value s x i).read r = Norm.value s (plane s (Ram.read x r) 0) (plane s (Ram.read x r) 1) i := by
  simp only [value,apply_ite (fun a : IntWire C ↦ a.read r),Scratch.centered_eq,
    Scratch.recover_eq,Ram.read_array]
  rfl

def subtotal (x : Ram C) (c k start n : ℕ) : IntWire C :=
  IntWire.sumRange (fun j ↦ (value s x (Norm.pos s c k j)).abs) start n

theorem subtotal_eq (x : Ram C) (c k start n : ℕ) (r : C.Input) :
    let acc := Norm.acc s (plane s (x.read r) 0) (plane s (x.read r) 1) c k
    acc start + (subtotal s x c k start n).read r = acc (start+n) := by
  dsimp only [subtotal]
  apply IntWire.read_sumRange
  intro j
  rw [Norm.acc,IntWire.read_abs,value_eq]

def row (x : Ram C) (i : ℕ) :=
  Reduce.sum (fun k ↦ subtotal s x i k 0 (Norm.visits s k))

theorem row_eq (x : Ram C) (i : ℕ) (r : C.Input) :
    (row s x i).read r = Reduction.block
      (Norm.terms s (plane s (x.read r) 0) (plane s (x.read r) 1) i) := by
  rw [row,Reduce.sum_eq]
  congr 1
  funext k
  simpa only [Reduce.reads,Norm.terms,Norm.acc,zero_add,Nat.zero_add] using subtotal_eq s x i k 0 (Norm.visits s k) r

def saturate (z : IntWire C) :=
  (z.unsigned 128).share (.lit (2^64-1)) fun a cap ↦
    let upper := IntWire.signed 64 (a.shr 64)
    mux (upper.lt (.const 1)) (a.clip 64) cap

theorem saturate_eq (z : IntWire C) (r : C.Input) :
    (saturate z).read r = Norm.saturate (z.read r) := by
  apply read_share
  intro D d a cap ha hc
  rw [IntWire.read_unsigned] at ha
  have low : a.read d % 2^64 = Sum.lo (z.read r) := by unfold Sum.lo; omega
  have high : a.read d / 2^64 = Sum.hi (z.read r) := by unfold Sum.hi; omega
  simp only [read_mux,IntWire.test_lt,Scratch.signed_eq,read_shr,high,IntWire.read_const,
    decide_eq_true_eq,read_clip,low,hc,read_lit,Norm.saturate]

def largest (x : Ram C) :=
  worst (lit 0) (fun i ↦ saturate (row s x i)) (Norm.size s)

theorem largest_eq (x : Ram C) (r : C.Input) :
    (largest s x).read r = Norm.largest s
      (Norm.terms s (plane s (x.read r) 0) (plane s (x.read r) 1)) := by
  rw [largest,worst_eq,Block.Word.worst,read_lit,Nat.zero_max]
  simp only [saturate_eq,row_eq,Norm.largest]
  rfl

def flag (a : NatWire C) :=
  mux ((a.lt (.lit (2^(s.gap-1)))).and (a.lt (.lit 108716359795))) (lit 0) (lit 3)

theorem flag_eq (a : NatWire C) (r : C.Input) :
    (flag s a).read r = Norm.flag s (a.read r) := by
  simp only [flag,read_mux,Flag.test_and,test_lt,read_lit,Bool.and_eq_true,decide_eq_true_eq,
    Norm.flag,Norm.permitted]

def record (u : Buffers) (x : Ram C) (a : NatWire C) :=
  let y := x.storeArray u 6 (s.gram 1) 4 (Norm.select s) fun i ↦ Scratch.normalize (value s x i)
  let b := larger (x.word 6 s.bound 8) a
  let st := larger (x.word 6 s.keyStatus 4) (flag s a)
  Ram.storeWord u (Ram.storeWord u y 6 s.bound 8 b) 6 s.keyStatus 4 st

theorem record_eq (u : Buffers) (x : Ram C) (a : NatWire C) (r : C.Input) :
    let B := x.read r
    let M := Norm.image s (plane s B 0) (plane s B 1) B.memory
    view u ((record s u x a).bits r) = u.save (Norm.record s
      (max (B.word 6 s.bound 8) (a.read r),max (B.word 6 s.keyStatus 4) (Norm.flag s (a.read r))) M) := by
  have image := Ram.paint_eq (Ram.memory x r) 6 (s.gram 1) 4 (Norm.select s)
    (fun i ↦ Scratch.normalize (value s x i))
  simp only [Scratch.normalize_eq,value_eq] at image
  have first := Ram.put_eq image 6 s.bound 8 (larger (x.word 6 s.bound 8) a)
  have last := Ram.put_eq first 6 s.keyStatus 4 (larger (x.word 6 s.keyStatus 4) (flag s a))
  rw [larger_eq,larger_eq,flag_eq,Ram.read_word,Ram.read_word] at last
  unfold record
  rw [Ram.storeWord_eq (Ram.storeWord_eq (Ram.storeArray_eq _ r _ _ 4 _ _ (by decide)) _ _ _ _)]
  exact save_eq _ _ _ last

def norm (u : Buffers) : Kernel u (Key.norm s u) where
  gates _ x :=
    x.share (largest s (wires u x)).wire fun y a ↦
      record s u (wires u y) (ofWord a)
  correct _ x r := by
    apply shared _ _ _ _ (fun z ↦ view u z = Key.norm s u (view u (x.bits r)))
    intro D d y a hy ha
    have h : (ofWord a).read d = (largest s (wires u x)).read r := by rw [read_ofWord,ha]; rfl
    have e := record_eq s u (wires u y) (ofWord a) d
    dsimp only at e
    rw [h,largest_eq,read_wires,read_wires,hy] at e
    exact e

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Gram
