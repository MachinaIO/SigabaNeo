import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Matrix
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Transform
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Recovery
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.PublicProposal

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.SamplePlan
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Store Compiled Scratch
variable (s : Shape) (u : Buffers) {C : Context}

def project (t : Modulus) : Kernel u (Sample.project s u t) where
  gates _ x :=
    let y := wires u x
    y.storeArray u 3 s.drawBytes 8 (fun i ↦ decide (i < s.coords))
      (fun i ↦ residue t.p (y.array 3 0 8 i))
  correct _ x r := by
    rw [Ram.storeArray_eq _ _ _ _ 8 _ _ (by decide)]
    apply save_eq
    rw [Ram.paint_eq (Ram.memory _ _)]
    simp only [residue_eq,Ram.read_array,read_wires]

def one (h : s.Valid) (t : Modulus) (i : ℕ) :
    Kernel u (Sample.publicOne s u t i) :=
  (project s u t).chain (Ntt.transform (Sample.liftNTT s t i) u h)
    |>.chain (Matrix.chunk (Sample.apProduct s t i) u 0 1)
    |>.chain (Ntt.transform (Sample.apNTT s t i) u h)

def publicAll (h : s.Valid) : Kernel u (Sample.publicAll s u) :=
  Pass.sequence (fun e : Modulus × ℕ ↦ fun _ ↦ Sample.publicOne s u e.1 e.2)
    (fun e ↦ one s u h e.1 e.2) s.basis.zipIdx

def part (x : NatWire C) (d : ℕ) (z : Bool) :=
  let p := Plane.prime z
  if s.components = 1 then adjust p x
  else if d = 0 then (x.clip s.scale).rem p
  else adjust p (((IntWire.signed 64 x).div (2^s.scale)).unsigned 64)

theorem part_eq (x : NatWire C) (d : ℕ) (z : Bool) (r : C.Input) :
    (part s x d z).read r = Lift.part s (x.read r) d z := by
  unfold part Lift.part
  split_ifs
  · exact adjust_eq ..
  · rw [read_rem,read_clip]
  · rw [adjust_eq,IntWire.read_unsigned,IntWire.read_div,signed_eq,Int.natCast_pow]
    rfl

def edits (y : Ram C) (i : ℕ) : List (Write C) :=
  let a (d : ℕ) (z : Bool) : Write C :=
    ⟨3,Plane.start s z+4*Plane.cell s.n s.components i d,4,part s (y.array 3 0 8 i) d z⟩
  if s.components = 1 then [a 0 false,a 0 true]
  else [a 0 false,a 0 true,a 1 false,a 1 true]

def lift : Kernel u (Sample.lift s u) where
  gates _ x := Write.store u (wires u x) s.coords (edits s (wires u x))
  correct _ x r := by
    rw [Write.store_eq (read_wires u x r)]
    apply save_eq
    apply Write.scatter_eq (by rw [read_wires,observe_memory])
    intro j _
    unfold edits Lift.edits
    split <;> simp only [List.map_cons,List.map_nil,Write.edit,Lift.edit,
      part_eq,Ram.read_array,read_wires]

def corrected (y : Ram C) (i : ℕ) :=
  let x := y.array 3 0 8 i
  let lo := y.array 3 s.drawBytes 4 i
  let hi := y.array 3 (s.drawBytes+4*(s.stride*s.n)) 4 i
  let v := if s.corrections = 1 then centered lo else recover lo hi
  (x.add (v.unsigned 64)).clip 64

theorem corrected_eq (y : Ram C) (i : ℕ) (r : C.Input) :
    (corrected s y i).read r = Finish.value s 0 ((y.read r).array 3 0 8 i)
      ((y.read r).array 3 s.drawBytes 4 i)
      ((y.read r).array 3 (s.drawBytes+4*(s.stride*s.n)) 4 i) := by
  simp only [corrected,read_clip,read_add,IntWire.read_unsigned,Finish.value,ite_true]
  split <;> simp only [centered_eq,recover_eq,Ram.read_array] <;> rfl

/-- Failure clears all coordinates. Success writes only the corrected vector. -/
def finish : Kernel u (Sample.finish s u) where
  gates _ x :=
    let y := wires u x
    Word.choose ((y.word 6 s.outStatus 4).eq (lit 0))
      (y.storeArray u 6 0 8 (fun i ↦ decide (i < s.m*s.n)) (corrected s y))
      (freeze u (y.paint 6 0 8 (fun i ↦ decide (i < s.coords)) (fun _ ↦ lit 0)))
  correct _ x r := by
    simp only [Word.bits_choose,test_eq,Ram.read_word,read_wires,read_lit,
      decide_eq_true_eq,Sample.finish]
    split
    · rename_i h
      rw [h,Ram.storeArray_eq _ _ _ _ 8 _ _ (by decide)]
      apply save_eq
      rw [Ram.paint_eq (Ram.memory _ _)]
      simp only [corrected_eq,read_wires,Finish.length,ite_true]
    · rename_i h
      apply save_eq
      rw [Ram.paint_eq (Ram.memory _ _)]
      simp only [read_lit,read_wires,Finish.value,Finish.length,ite_eq_right h]

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.SamplePlan
