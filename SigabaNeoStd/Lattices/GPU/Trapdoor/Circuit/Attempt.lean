import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Accept

/-!
# A single perturbation attempt

An exhausted white warp stops the sampler. An accepted proposal returns
all its coordinates. Only rejection selects the next candidate.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open Cslib Transform PtxSym SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix

variable {C : Context} {r : C.Input} {b w : ℕ} {pub : Public w} {t : Secret w}

open Stream Cslib.Probability
set_option synthInstance.maxSize 2048

abbrev Candidate (C : Context) (w : ℕ) := Result C ((136+w)*1024)

theorem Represents.failure {α : Type} {m : ℕ} (r : C.Input) (f : α → BitVec (64*m)) :
    Represents r (halt m false) f none :=
  ⟨by rw [halt, ok_cat]; rfl, by simp⟩

def correctionCoin (a : Feed C 3) : Word C 192 :=
  (a 0).cat ((a 1).cat (a 2))

theorem correctionCoin_eq {a : Feed C 3} {v : Words64 3} (ha : Reads r a v) :
    ((correctionCoin a).bits r).toNat = (coin3 (triple v)).val := by
  simp only [correctionCoin, Word.bits_cat, BitVec.toNat_append_eq_mul_add, ha 0, ha 1, ha 2]
  change (v 0).val * 2^128 + ((v 1).val * 2^64 + (v 2).val) =
    (v 0).val * 2^128 + (v 1).val * 2^64 + (v 2).val
  rw [Nat.add_assoc]

def chooseProposal (b : ℕ) (key aux : Tiles C (w*136)) (z : Prepared C w)
    (coin : Word C 192) (x later : Candidate C w) : Candidate C w :=
  let test := acceptProposal b key aux z (values x) coin
  Word.choose (ok x) (Word.choose (isSet test 0) x later) (halt _ false)

theorem chooseProposal_eq (h : Generated b pub t)
    {key aux : Tiles C (w*136)} {z : Prepared C w} {coin : Word C 192}
    {x later : Candidate C w} {v : Run.Proposal b w} {tail : Option (Generated.Coordinates w)}
    (hk : key.bits r = secretBits t)
    (hd : aux.bits r = tiles auxTable finProdFinEquiv (keyLimb 1811939329 t))
    (hz : z.bits r = preparedBits t)
    (hc : (coin.bits r).toNat = (coin3 (triple v.2)).val)
    (hx : Represents r x (rowBits finSumFinEquiv) (Run.white h v.1))
    (hl : Represents r later (rowBits finSumFinEquiv) tail) :
    Represents r (chooseProposal b key aux z coin x later) (rowBits finSumFinEquiv)
      ((Run.proposal h v).getD tail) := by
  rw [Run.proposal_eq, Run.proposalWith]
  cases e : Run.white h v.1 with
  | none =>
    refine (Represents.failure r _).transport ?_
    rw [chooseProposal, Word.bits_choose, hx.1, e]
    rfl
  | some p =>
    have hm : some p ∈ (whiteLaw w h.base).support := by
      rw [← Run.white_law h, PMF.mem_support_map_iff]
      exact ⟨v.1, PMF.mem_support_uniformOfFintype _, e⟩
    have ha := acceptProposal_eq h (whiteLaw_bound hm) hk hd hz (hx.2 p e) hc
    simp only
    cases ht : Decision.accept (flatFin (rowX t)) (Decision.shift b) p (coin3 (triple v.2)) with
    | false =>
      refine hl.transport ?_
      rw [chooseProposal, Word.bits_choose, hx.1, e, Option.isSome_some, ite_eq_left rfl, Word.bits_choose,
        isSet_eq, ha, ht]
      rfl
    | true =>
      rw [e] at hx
      refine hx.transport ?_
      rw [chooseProposal, Word.bits_choose, hx.1, Option.isSome_some, ite_eq_left rfl, Word.bits_choose,
        isSet_eq, ha, ht]
      rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
