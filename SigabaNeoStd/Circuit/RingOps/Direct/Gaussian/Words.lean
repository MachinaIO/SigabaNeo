import SigabaNeoStd.Circuit.RingOps.Direct.Samplers
import SigabaNeoStd.Circuit.RingOps.Gaussian
import SigabaNeoStd.Circuit.Direct.Gaussian

/-! Big-endian fields of a fixed tape, as list slices and as wires. -/
namespace SigabaNeo.Circuit.Direct.Kernels

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Lattices.Algo.NegaG
open Block Mersenne Compiler
open SigabaNeo.Tape (bitsVal bitsVal_lt)
set_option autoImplicit false

variable {w i : Nat}

/-- The value of w wires whose most significant bit comes first. -/
def word (y : Bus) (off w : Nat) : Nat := bits w (fun i => y (off+(w-1-i)))

theorem word_lt (y : Bus) (off w : Nat) : word y off w < 2^w := bits_lt _ _

theorem word_bit (y : Bus) (off : Nat) (hi : i < w) :
    (word y off w).testBit i = y (off+(w-1-i)) := bits_at _ hi

theorem word_high (y : Bus) (off : Nat) (hi : w ≤ i) : (word y off w).testBit i = false :=
  Nat.testBit_lt_two_pow ((word_lt y off w).trans_le (Nat.pow_le_pow_right (by decide) hi))

theorem word_congr {y z : Bus} {p q : Nat} (h : ∀ i < w, y (p+i) = z (q+i)) :
    word y p w = word z q w :=
  bits_eq (fun i _ => h _ (by omega))

theorem bigEndian_read (y : Bus) (off w i : Nat) :
    (Pin.read y ∘ bigEndian off w) i = (word y off w).testBit i := by
  simp only [Function.comp_apply,bigEndian]
  split
  · rename_i h
    rw [word_bit y off h]
    rfl
  · rename_i h
    rw [word_high y off (by omega)]
    rfl

theorem bitsVal_bit (l : List Bool) (hi : i < l.length) :
    (bitsVal l).testBit i = stream l (l.length-1-i) := by
  have e : Component.bitsBE l.length (bitsVal l) = l := by
    rw [← Ops.ofBits_eq_bitsVal]
    exact Ops.bitsBE_ofBits l
  have he : stream (Component.bitsBE l.length (bitsVal l)) (l.length-1-i) =
      (bitsVal l).testBit i := by
    simp [Component.bitsBE,stream,List.getD,show l.length-1-i < l.length by omega,
      show l.length-1-(l.length-1-i) = i by omega]
  rw [← he,e]

theorem slice_length (l : List Bool) (off w : Nat) (h : off+w ≤ l.length) :
    ((l.drop off).take w).length = w := by
  rw [List.length_take,List.length_drop]
  omega

theorem slice_stream (l : List Bool) (off : Nat) (hi : i < w) :
    stream ((l.drop off).take w) i = stream l (off+i) := by
  rw [stream_take,ite_eq_left hi,stream_drop]

/-- A big-endian field of a list. -/
def fieldV (l : List Bool) (off w : Nat) : Nat := bitsVal ((l.drop off).take w)

theorem val_word (l : List Bool) (off w : Nat) (h : off+w ≤ l.length) :
    fieldV l off w = word (stream l) off w := by
  have hs := slice_length l off w h
  have hb := bitsVal_lt ((l.drop off).take w)
  rw [hs] at hb
  symm
  apply bits_nat hb
  intro i hi
  rw [bitsVal_bit _ (by omega),hs,slice_stream l off (by omega)]

/-- A field of a list which is visible on a bus from a base offset. -/
theorem field_bus (l : List Bool) (z : Bus) (b off w n : Nat) (hl : l.length = n)
    (hw : off+w ≤ n) (hz : ∀ i < n, z (b+i) = stream l i) :
    fieldV l off w = word z (b+off) w := by
  rw [val_word l off w (by omega)]
  apply word_congr
  intro i hi
  rw [Nat.add_assoc,hz _ (by omega)]

end SigabaNeo.Circuit.Direct.Kernels
