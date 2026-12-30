import SigabaNeoStd.Lattices.GPU.Circuit.Barrett
import SigabaNeoStd.Lattices.GPU.Circuit.Vector
import SigabaNeoStd.Lattices.GPU.Run.Product.Rows
import SigabaNeoStd.Lattices.GPU.Run.Product.Dot

/-! # Paired row dot products in evaluation form

The CUDA entry accumulates both weight rows in a single grid launch.
The binary interface fixes the public table and retains both results in
row order. The projection to a mathematical inner product is `row_dot`.
-/
namespace SigabaNeo.Lattices.GPU.Product
open Fixed Hardware PtxSym
open Fixed.Unsigned (Word)

structure Shape where
  digits : ℕ
  limbs : ℕ
  valid : Range limbs
  positive : 0 < digits
  small : digits < 2^32
  fits : 8*(3*digits*width limbs + 2*width limbs) + 8*(49168*limbs) +
    (68*1024*1024 + 120) < 2^47

namespace Shape
abbrev n (p : Shape) := width p.limbs
theorem input (p : Shape) : 0 < p.digits*p.n := Nat.mul_pos p.positive p.valid.width_pos
theorem weights (p : Shape) : 0 < 2*p.digits*p.n :=
  Nat.mul_pos (Nat.mul_pos (by decide) p.positive) p.valid.width_pos
theorem out (p : Shape) : 0 < 2*p.n := Nat.mul_pos (by decide) p.valid.width_pos

theorem addressable (p : Shape) : 2*p.digits*p.n < 2^60 := by
  have h := p.fits
  rw [Nat.mul_assoc 3] at h
  rw [Nat.mul_assoc 2]
  unfold n
  omega

def call (p : Shape) (x y t : ByteArray) : Call 3 :=
  ⟨Grid.config (Grid.blocksFor p.n), pairedParams p.digits p.limbs, ![x,y,t], fun _ => 8*(2*p.n), 0⟩

theorem call_fits (p : Shape) (x y t : ByteArray) (hx : x.size = 8*(p.digits*p.n))
    (hy : y.size = 8*(2*p.digits*p.n)) (ht : t.size = 8*(49168*p.limbs)) :
    (p.call x y t).Fits 0 := by
  have h := p.fits
  rw [Nat.mul_assoc 3] at h
  simp [call, Call.Fits, Fin.sum_univ_succ, pairedParams, hx, hy, ht, n]
  rw [Nat.mul_assoc 2]
  omega

end Shape

def rowDotProduct (p : Shape) (table : ByteArray) :=
  binaryCircuit ⟨"RowDotProduct",by decide⟩ p.input p.weights p.out
    fun a b => paired net p.digits p.n a b (fun i => .lit (wordAt table i))

def rowDotProductGPU (p : Shape) (table : ByteArray) :=
  binaryWith p.input p.weights p.out rowDotProductArt (fun a b => p.call a b table)
    (fun a b => paired raw p.digits p.n a b (wordAt table))

theorem rowDotProduct_correct (p : Shape) (table : ByteArray) (ht : table.size = 8*(49168*p.limbs)) :
    (rowDotProductGPU p table).Correct (rowDotProduct p table) .grounded := by
  unfold rowDotProductGPU rowDotProduct
  refine binary_with_correct rowDotProduct_ptx_decoded
    (fun a b ha hb => p.call_fits _ _ _ ha hb ht) ?_ ?_
  · intro a b ha hb
    exact pairedTerminates p.valid p.positive p.small p.addressable ![a,b,table] (by
      intro j; fin_cases j
      · exact ha
      · exact hb
      · exact ht)
  · intro C a b x i _
    rw [paired_value]
    simp only [Word.value_lit]

end SigabaNeo.Lattices.GPU.Product
