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

/-- Store each recovered component once with bias 2^63. This makes the
bias corrections in the squares and the cross product shifts. -/
abbrev Components (C : Context) := Word C (64*s.components*s.cells)

def components (x : Ram C) : Components s C :=
  Word.collectBlocks (fun i ↦ Word.collectBlocks (fun d ↦
    ((recoverAt s x i d).data.add (lit (2^63-Shape.main*Shape.aux))).low 64)
      s.components) s.cells

theorem components_work (x : Ram C) :
    (components s x).net.schedule.count =
      ∑ i ∈ Finset.range s.cells, ∑ d ∈ Finset.range s.components,
        ((recoverAt s x i d).data.add (lit (2^63-Shape.main*Shape.aux))).wire.net.schedule.count := by
  simp only [components,Word.collectBlocks_work,NatWire.low,Word.slice_work]

def component (z : Components s C) (i d : ℕ) : IntWire C :=
  ⟨ofWord (block 64 (block (64*s.components) z i) d),2^63⟩

def upper (z : Components s C) (i : ℕ) :=
  if s.components = 1 then IntWire.const 0 else component s z i 1

def sampleAt (z : Components s C) (i : ℕ) :=
  (component s z i 0).add ((upper s z i).scale (2^s.scale))

def lane (z : Components s C) (j c k : ℕ) : IntWire C :=
  if index c k < s.cells then
    let a := component s z (index c k) 0
    let b := upper s z (index c k)
    if j = 0 then a.mul a else if j = 1 then (a.mul b).scale 2 else b.mul b
  else IntWire.const 0

abbrev data (x : Ram C) (r : C.Input) := Sample.planeData s (x.read r)

theorem recoverAt_eq (x : Ram C) (i d : ℕ) (r : C.Input) :
    (recoverAt s x i d).read r = coeff s (data s x r 0) (data s x r 1) i d := by
  simp only [recoverAt,plane,recover_eq,Ram.read_array]; rfl

section
variable {D : Context} {t : D.Input} {x : Ram C} {z : Components s D}
    (hz : z.bits t = (components s x).bits r)
include hz

theorem component_eq (i d : ℕ) (hi : i < s.cells) (hd : d < s.components) :
    (component s z i d).read t = coeff s (data s x r 0) (data s x r 1) i d := by
  let a := recoverAt s x i d
  have fit : |a.read r| < 2^63 := by
    dsimp only [a]
    rw [recoverAt_eq]
    exact Sum.recover_bound (Bank.word_lt ..) _
  have ha : a.read r = (a.data.read r:ℤ) - (Shape.main*Shape.aux:ℕ) := rfl
  have bound : a.data.read r + (2^63-Shape.main*Shape.aux) < 2^64 := by
    rw [abs_lt] at fit
    unfold Shape.main Shape.aux at *
    omega
  have elem : (block 64 (block (64*s.components) z i) d).bits t =
      (a.data.add (lit (2^63-Shape.main*Shape.aux)) |>.low 64).bits r := by
    rw [block,block,Word.bits_slice,Word.bits_slice,hz,components]
    exact (congrArg (BitVec.extractLsb' (64*d) 64)
      (Word.blockAt_collect _ _ _ hi)).trans (Word.blockAt_collect _ _ _ hd)
  rw [component,IntWire.read,read_ofWord,elem,bits_low,BitVec.toNat_ofNat,read_add,
    read_lit,Nat.mod_eq_of_lt bound,← recoverAt_eq]
  change _ - ((2^63 : ℕ) : ℤ) = a.read r
  unfold Shape.main Shape.aux at *
  omega

theorem upper_eq (i : ℕ) (hi : i < s.cells) :
    (upper s z i).read t = highCoeff s (data s x r 0) (data s x r 1) i := by
  unfold upper highCoeff
  split
  · exact IntWire.read_const ..
  · exact component_eq s hz i 1 hi (by have := s.components_range; omega)

theorem sampleAt_eq (i : ℕ) (hi : i < s.cells) :
    (sampleAt s z i).read t = sample s (data s x r 0) (data s x r 1) i := by
  rw [sampleAt,IntWire.read_add,IntWire.read_scale,
    component_eq s hz i 0 hi s.components_range.1,upper_eq s hz i hi,
    Int.natCast_pow,Int.cast_ofNat_Int,sample]

theorem lane_eq (j c : ℕ) :
    Reduce.reads (lane s z j c) t = row s (data s x r 0) (data s x r 1) j c := by
  funext k
  by_cases h0 : j = 0 <;> by_cases h1 : j = 1 <;> by_cases h : index c k < s.cells
  all_goals
    simp only [Reduce.reads,lane,Sum.NormV.row,h0,h1,h,one_ne_zero,↓reduceIte,
      Sum.NormV.sq,Sum.NormV.cross,Sum.NormV.low,Sum.NormV.high,IntWire.read_mul,
      IntWire.read_const,IntWire.read_scale,Int.cast_ofNat_Int,mul_comm _ (2:ℤ),
      mul_zero]
  all_goals
    simp only [upper_eq s hz _ h,component_eq s hz _ 0 h s.components_range.1]

def subtotal (b : Components s C) (i : ℕ) :=
  Reduce.sum (lane s b (i/s.tiles) (i%s.tiles))

theorem subtotal_eq (i : ℕ) :
    (subtotal s z i).read t = value s (data s x r 0) (data s x r 1) i := by
  rw [subtotal,Reduce.sum_eq,lane_eq s hz,value]

end

def norm (u : Buffers) : Kernel u (Sample.norm s u) where
  gates _ x :=
    x.share (components s (wires u x)) fun frame y ↦
      let v := Word.collectBlocks (fun i ↦ split (sampleAt s y i)) s.cells
      let a := Word.collectBlocks (fun i ↦ split (subtotal s y i)) (s.tiles*passes s)
      frame.share (v.cat a) fun b z ↦
        let f := block (64+64) (Word.upper ((64+64)*s.cells) ((64+64)*(s.tiles*passes s)) z)
        let g := block (64+64) (Word.lower ((64+64)*s.cells) ((64+64)*(s.tiles*passes s)) z)
        let w := (wires u b).paint 3 s.v 8 (fun j ↦ decide (j < 2*s.cells)) (limb f)
        freeze u (w.paint 3 (Sum.origin s) 8 (fun j ↦ decide (j < 2*(s.tiles*passes s))) (limb g))
  correct _ x r := by
    apply shared _ _ _ _ (fun v ↦ view u v = Sample.norm s u (view u (x.bits r)))
    intro E e frame y hf hy
    apply shared _ _ _ _ (fun v ↦ view u v = Sample.norm s u (view u (x.bits r)))
    intro D d b z hb hz
    rw [hf] at hb
    rw [Word.bits_cat] at hz
    obtain ⟨l,t⟩ := Word.split_bits hz
    apply save_eq
    unfold heapImage
    apply write_eq
    · apply write_eq (by rw [read_wires,hb,observe_memory])
      intro i hi
      rw [block,Word.bits_slice,l]
      refine (Word.blockAt_collect _ _ _ hi).trans ?_
      rw [split_eq,sampleAt_eq s hy i hi,data,read_wires]
    · intro i hi
      rw [block,Word.bits_slice,t]
      refine (Word.blockAt_collect _ _ _ hi).trans ?_
      rw [split_eq,subtotal_eq s hy,data,read_wires]

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Totals
