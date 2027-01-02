import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Accumulator

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.Totals
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Store Compiled Compiled.Sum.NormV Scratch
variable (s : Shape) {C : Context} {r : C.Input}

def plane (x : Ram C) (j i : ℕ) := x.array 3 (Sum.NormV.plane s j) 4 i

def recoverAt (x : Ram C) (i d : ℕ) :=
  recover (plane s x 0 (cell s i d)) (plane s x 1 (cell s i d))

def upper (x : Ram C) (i : ℕ) :=
  if s.components = 1 then IntWire.const 0 else recoverAt s x i 1

def sampleAt (x : Ram C) (i : ℕ) :=
  (recoverAt s x i 0).add ((upper s x i).scale (2^s.scale))

def lane (x : Ram C) (j c k : ℕ) : IntWire C :=
  let a := if index c k < s.cells then recoverAt s x (index c k) 0 else IntWire.const 0
  let b := if index c k < s.cells then upper s x (index c k) else IntWire.const 0
  if j = 0 then a.mul a else if j = 1 then (a.mul b).scale 2 else b.mul b

abbrev data (x : Ram C) (r : C.Input) := Sample.planeData s (x.read r)

theorem recoverAt_eq (x : Ram C) (i d : ℕ) (r : C.Input) :
    (recoverAt s x i d).read r = coeff s (data s x r 0) (data s x r 1) i d := by
  simp only [recoverAt,plane,recover_eq,Ram.read_array]; rfl

theorem upper_eq (x : Ram C) (i : ℕ) (r : C.Input) :
    (upper s x i).read r = highCoeff s (data s x r 0) (data s x r 1) i := by
  unfold upper highCoeff
  split <;> simp only [IntWire.read_const,recoverAt_eq]

theorem sampleAt_eq (x : Ram C) (i : ℕ) (r : C.Input) :
    (sampleAt s x i).read r = sample s (data s x r 0) (data s x r 1) i := by
  rw [sampleAt,IntWire.read_add,IntWire.read_scale,recoverAt_eq,upper_eq,
    Int.natCast_pow,Int.cast_ofNat_Int,sample]

theorem lane_eq (x : Ram C) (j c : ℕ) (r : C.Input) :
    Reduce.reads (lane s x j c) r = row s (data s x r 0) (data s x r 1) j c := by
  funext k
  by_cases h0 : j = 0 <;> by_cases h1 : j = 1 <;> by_cases h : index c k < s.cells <;>
    simp only [Reduce.reads,lane,Sum.NormV.row,h0,h1,h,one_ne_zero,↓reduceIte,
      Sum.NormV.sq,Sum.NormV.cross,Sum.NormV.low,Sum.NormV.high,IntWire.read_mul,
      IntWire.read_const,IntWire.read_scale,upper_eq,recoverAt_eq,Int.cast_ofNat_Int,
      mul_comm _ (2:ℤ)]

def subtotal (x : Ram C) (i : ℕ) :=
  Reduce.sum (lane s x (i/s.tiles) (i%s.tiles))

theorem subtotal_eq (x : Ram C) (i : ℕ) (r : C.Input) :
    (subtotal s x i).read r = value s (data s x r 0) (data s x r 1) i := by
  rw [subtotal,Reduce.sum_eq,lane_eq,value]

def norm (u : Buffers) : Kernel u (Sample.norm s u) where
  gates _ x :=
    let y := wires u x
    let v := Word.collectBlocks (fun i ↦ split (sampleAt s y i)) s.cells
    let a := Word.collectBlocks (fun i ↦ split (subtotal s y i)) (s.tiles*passes s)
    x.share (v.cat a) fun b z ↦
      let f := block (64+64) (Word.upper ((64+64)*s.cells) ((64+64)*(s.tiles*passes s)) z)
      let g := block (64+64) (Word.lower ((64+64)*s.cells) ((64+64)*(s.tiles*passes s)) z)
      let w := (wires u b).paint 3 s.v 8 (fun j ↦ decide (j < 2*s.cells)) (limb f)
      freeze u (w.paint 3 (Sum.origin s) 8 (fun j ↦ decide (j < 2*(s.tiles*passes s))) (limb g))
  correct _ x r := by
    apply shared _ _ _ _ (fun v ↦ view u v = Sample.norm s u (view u (x.bits r)))
    intro D d b z hb hz
    rw [Word.bits_cat] at hz
    obtain ⟨l,t⟩ := Word.split_bits hz
    apply save_eq
    unfold heapImage
    apply write_eq
    · apply write_eq (by rw [read_wires,hb,observe_memory])
      intro i hi
      rw [block,Word.bits_slice,l]
      refine (Word.blockAt_collect _ _ _ hi).trans ?_
      rw [split_eq,sampleAt_eq,data,read_wires]
    · intro i hi
      rw [block,Word.bits_slice,t]
      refine (Word.blockAt_collect _ _ _ hi).trans ?_
      rw [split_eq,subtotal_eq,data,read_wires]

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Totals
