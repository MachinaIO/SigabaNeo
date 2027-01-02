import SigabaNeoStd.GPU.PTX.Block.Preserve
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Product128
import SigabaNeoStd.GPU.PTX.Block.PairStore
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DigitArguments

/-! # Two-word arrays of signed coefficients and partial sums -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

def limb (v : ℕ → ℤ) (j : ℕ) := if j%2 = 0 then lo (v (j/2)) else hi (v (j/2))

def writeArray (M : Mem) (k base n : ℕ) (v : ℕ → ℤ) :=
  Word.paint M k base 8 (fun j => decide (j < 2*n)) (limb v)

variable {M N : Mem} {k base n i : ℕ} {v : ℕ → ℤ} {l : Loc} {z : ℤ}

theorem limb_lt (v : ℕ → ℤ) (j : ℕ) : limb v j < 2^(8*8) := by
  unfold limb
  split
  · exact lo_lt _
  · exact hi_lt _

theorem writeArray_at (h : i < n) :
    signedPair (writeArray M k base n v) k (base+16*i) (v i) := by
  have get (j : ℕ) (hj : j < 2*n) :
      Word.At (writeArray M k base n v) k (base+8*j) 8 (limb v j) :=
    Word.atPaint (select:=fun j => decide (j < 2*n)) (decide_eq_true hj) (limb_lt _ _)
  have low := get (2*i) (by omega)
  have high := get (2*i+1) (by omega)
  rw [limb,ite_eq_left (by omega),show 2*i/2 = i by omega,
    show 8*(2*i) = 16*i by omega] at low
  rw [limb,ite_eq_right (by omega),show (2*i+1)/2 = i by omega,
    show base+8*(2*i+1) = base+16*i+8 by omega] at high
  exact ⟨low,high⟩

theorem writeArray_frame (h : ∀ i < n, ¬bytes k (base+16*i) 16 l) :
    writeArray M k base n v l = M l := by
  apply Word.paint_miss _ _ (by decide)
  intro j hj
  have lt := of_decide_eq_true hj
  rintro ⟨b,hb,rfl⟩
  exact h (j/2) (by omega) ⟨8*(j%2)+b,by omega,by congr 1; omega⟩

theorem agreePair (h : signedPair M k base z)
    (eq : ∀ l, bytes k base 16 l → M l = N l) : signedPair N k base z :=
  ⟨h.1.agree (fun l hl => eq l ((Word.adjacent (w:=8)).mp (Or.inl hl))),
    h.2.agree (fun l hl => eq l ((Word.adjacent (w:=8)).mp (Or.inr hl)))⟩

theorem vectorPair {e : Env Reg Loc} {sp : Win} {p : ℕ}
    (h : signedPair M k base z) (loc : e.elems sp 16 1 p = some [Word.heapBytes k base 16]) :
    WriteVector e M sp 8 p [u (lo z),u (hi z)] (bytes k base 16) := by
  refine Word.writePair ?_ ?_ loc
  · rw [word_lo]
    exact h.1
  · rw [word_hi]
    exact h.2

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
