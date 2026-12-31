import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.White
import SigabaNeoStd.Lattices.GPU.Trapdoor.Layout

/-!
# Mapping CUDA word addresses to white-warp inputs

A round occupies one or two 32-word stripes. The 24 triples that
follow the stripes are reserved for undecided comparisons.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric

variable {C : Context} {r : C.Input} {b m n k : ℕ}

abbrev Feed (C : Context) (n : ℕ) := Fin n → U64 C

def Reads (r : C.Input) (a : Feed C n) (v : Words64 n) :=
  ∀ i, ((a i).bits r).toNat = (v i).val

def firstPart (a : Feed C (n+m)) : Feed C n := fun i ↦ a (i.castAdd m)
def lastPart (a : Feed C (n+m)) : Feed C m := fun i ↦ a (i.natAdd n)
def eachPart (a : Feed C (k*n)) (i : Fin k) : Feed C n := fun j ↦ a (finProdFinEquiv (i,j))

theorem readBits {a : U64 C} {v : Word64} (h : (a.bits r).toNat = v.val) :
    a.bits r = wordBits v := BitVec.eq_of_toNat_eq (h.trans (wordBits_val v).symm)

def whiteHeader (h : ℕ) (a : Feed C (stepWords h)) : Word C 128 :=
  let extra : U64 C := if e : 2^21 < h then a ⟨1, by rw [stepWords, ite_eq_left e]; decide⟩
    else .constant 64 0
  extra.cat (a ⟨0, by unfold stepWords; split <;> decide⟩)

theorem whiteHeader_eq {h : ℕ} {a : Feed C (stepWords h)} {v : Words64 (stepWords h)}
    (ha : Reads r a v) : (whiteHeader h a).bits r = headBits v := by
  simp only [whiteHeader, headBits, firstWord, extraWord, Word.bits_cat, readBits (ha _)]
  split
  · rw [readBits (ha _)]
  · rw [Word.bits_constant]; rfl

def suffix (a : Feed C 3) : Word C 193 :=
  (Word.constant 1 1).cat (tabulate 3 a)

theorem suffix_eq {a : Feed C 3} {v : Words64 3} (ha : Reads r a v) :
    (suffix a).bits r = moreBits v := by
  rw [suffix, Word.bits_cat, Word.bits_constant, moreBits]
  exact congrArg (BitVec.append (BitVec.ofBool true)) (tabulate_eq (fun i ↦ readBits (ha i)))

def headers (b : ℕ) (a : Feed C (Layout.warpWords b)) :=
  tabulate 768 fun i ↦ whiteHeader (whiteHalf b) fun j ↦
    firstPart (m := 24*3) a (Layout.laneIndex _ (i,j))

def suffixes (b : ℕ) (a : Feed C (Layout.warpWords b)) :=
  tabulate 24 fun i ↦ suffix (eachPart (lastPart (m := 24*3) a) i)

theorem headers_eq {a : Feed C (Layout.warpWords b)} {v : Words64 (Layout.warpWords b)}
    (ha : Reads r a v) : HeadersAt r (headers b a) (Layout.warp b v).1 := by
  apply Queue.of_eq
  apply tabulate_eq
  intro i
  apply whiteHeader_eq
  intro j
  exact ha _

theorem suffixes_eq {a : Feed C (Layout.warpWords b)} {v : Words64 (Layout.warpWords b)}
    (ha : Reads r a v) : ReserveAt r (suffixes b a) (Layout.warp b v).2 := by
  apply Queue.of_eq
  apply tabulate_eq
  intro i
  apply suffix_eq
  intro j
  exact ha _

def whiteWarp (b : ℕ) (a : Feed C (Layout.warpWords b)) : Result C 128 :=
  whiteLoop b 128 768 (.constant _ 128) (headers b a) (suffixes b a)

theorem whiteWarp_eq (hb : 2 ≤ b)
    {a : Feed C (Layout.warpWords b)} {v : Words64 (Layout.warpWords b)} (ha : Reads r a v) :
    Stores r (whiteWarp b a) id (readWhite hb (Layout.warp b v)) :=
  whiteLoop_eq hb 768 id (by rw [Word.bits_constant]; rfl) le_rfl (headers_eq ha) (suffixes_eq ha)

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
