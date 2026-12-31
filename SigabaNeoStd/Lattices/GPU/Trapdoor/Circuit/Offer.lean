import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Shapes
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Result
import SigabaNeoStd.Lattices.GPU.Trapdoor.Warp

/-!
# Prefix pairs and suffix triples

The word that follows a short prefix is never read. An empty suffix
queue supplies zeros to the combinational comparison. Its valid bit
decides whether a requested suffix can be served.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open SigabaNeo.Fixed.Unsigned (blockAt)
open SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric

variable {C : Context} {r : C.Input} {b n k t h : ℕ}

def wordBits (w : Word64) := BitVec.ofNat 64 w.val

theorem wordBits_val (w : Word64) : (wordBits w).toNat = w.val := by
  rw [wordBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt]

def headBits (v : Words64 (stepWords h)) : BitVec 128 :=
  wordBits (extraWord v) ++ wordBits (firstWord v)

def moreBits (v : Words64 3) : BitVec 193 :=
  BitVec.ofBool true ++ arrayBits 3 (fun i ↦ wordBits (v i))

def more (w : Word C 193) (i : Fin 3) : U64 C := atBlock w 64 i.val

theorem more_eq {w : Word C 193} {v : Words64 3} (hw : w.bits r = moreBits v) (i : Fin 3) :
    ((more w i).bits r).toNat = (v i).val := by
  rw [more, atBlock_eq, hw, moreBits, blockAt, extract_below (by omega)]
  exact (congrArg BitVec.toNat (arrayBits_at (fun i ↦ wordBits (v i)) i)).trans (wordBits_val _)

theorem more_empty {w : Word C 193} (hw : w.bits r = 0) (i : Fin 3) :
    ((more w i).bits r).toNat = ((0 : Words64 3) i).val := by
  rw [more, atBlock, slice_nat, hw]
  simp

def offer (b : ℕ) (a : Word C 128) (w : Word C 193) : Word C 130 :=
  draw (whiteHalf b) (whiteShape b) (.constant 128 0)
    (a.slice 0 64) (a.slice 64 64) (more w 0) (more w 1) (more w 2)

theorem offer_eq (hb : 2 ≤ b) {a : Word C 128} {w : Word C 193}
    {v : Words64 (stepWords (whiteHalf b))} {s : Words64 3}
    (ha : a.bits r = headBits v) (hw : ∀ i, ((more w i).bits r).toNat = (s i).val) :
    (offer b a w).bits r = answer (((whiteSlot hb).read v).result s) := by
  let := (white_scale hb).ne
  change _ = answer ((request (Source.white b) v).result s)
  rw [request_result _ (Double.PTX.white_supported hb)]
  apply draw_eq (white_ready hb)
  · rw [Word.bits_constant]; rfl
  · rw [Word.bits_slice, ha, headBits, BitVec.extractLsb'_append_eq_right, wordBits_val]
  · rw [Word.bits_slice, ha, headBits, BitVec.extractLsb'_append_eq_left, wordBits_val]
  · exact hw 0
  · exact hw 1
  · exact hw 2

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
