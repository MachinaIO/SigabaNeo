import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Refinement

/-!
# Key-dependent data for the correction test

The primary cache is computed once, then inverted once. Both the
second cache and the bound come from these same signed coefficients.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open Cslib Transform PtxSym SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix

variable {C : Context} {r : C.Input} {b w : ℕ} {pub : Public w} {t : Secret w}

def highPart {m n : ℕ} (a : Word C (m+n)) : Word C m := a.slice n m
def lowPart {m n : ℕ} (a : Word C (m+n)) : Word C n := a.slice 0 n

theorem highPart_eq {m n : ℕ} {a : Word C (m+n)} {x : BitVec m} {y : BitVec n}
    (ha : a.bits r = x ++ y) : (highPart a).bits r = x := by
  rw [highPart, Word.bits_slice, ha, BitVec.extractLsb'_append_eq_left]

theorem lowPart_eq {m n : ℕ} {a : Word C (m+n)} {x : BitVec m} {y : BitVec n}
    (ha : a.bits r = x ++ y) : (lowPart a).bits r = y := by
  rw [lowPart, Word.bits_slice, ha, BitVec.extractLsb'_append_eq_right]

abbrev Prepared (C : Context) (w : ℕ) :=
  Word C (64 + (32*1024*(w*w) + 32*1024*(w*w)))

noncomputable def preparedBits (t : Secret w) :=
  BitVec.ofNat 64 (rowBound (flatFin (rowX t))) ++
    (tiles mainTable finProdFinEquiv (gramLimb 2013265921 t) ++
      tiles auxTable finProdFinEquiv (gramLimb 1811939329 t))

def prepare (key : Tiles C (w*136)) : Prepared C w :=
  (gramTiles key).share (.constant 0 0) fun g _ ↦
    g.share (invertGram g) fun g s ↦ (matrixBound s).cat (g.cat (gramAux s))

theorem prepare_eq (h : Generated b pub t) {key : Tiles C (w*136)}
    (hk : key.bits r = secretBits t) : (prepare key).bits r = preparedBits t := by
  have ht := (generated_row (η := 2) (b := b) h.generated.choose_spec).2
  unfold prepare
  apply Word.share_eq
  intro D s g _ hg _
  have he := hg.trans (gramTiles_eq hk)
  have hi := invertGram_eq he
  apply Word.share_eq
  intro E z a u ha hu
  have hv := hi.transport hu
  rw [Word.bits_cat, Word.bits_cat, ha, he, gramAux_eq ht hv, preparedBits]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [matrixBound_eq ht h.digits hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    ((rowBound_le h).trans_lt (by decide))]

theorem preparedBound (h : Generated b pub t) {z : Prepared C w}
    (hz : z.bits r = preparedBits t) :
    ((highPart z).bits r).toNat = rowBound (flatFin (rowX t)) := by
  rw [highPart_eq hz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((rowBound_le h).trans_lt (by decide))]

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
