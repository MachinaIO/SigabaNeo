import SigabaNeoStd.Lattices.GPU.Trapdoor.Parameters
import SigabaNeoStd.Lattices.GPU.Trapdoor.Inputs
import SigabaNeoStd.Lattices.Trapdoor.MP12.ReadScript

/-!
# Conditional word consumption in the scalar kernels

The proposal reads the optional offset word only for large buckets.
A request for the final three words depends only on the first 26 bits
of the comparison coin and the candidate. This is why it is valid to
leave all three words for the next proposal on a decisive prefix.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

open SigabaNeo.Lattices.Trapdoor.MP12.Stream

def triple : Words64 3 ≃ Word64 × Word64 × Word64 :=
  (Fin.consEquiv (fun _ : Fin 3 ↦ Word64)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) (finTwoArrowEquiv _))

namespace Geometric

open Shape (stepWords)

variable {h : ℕ} {s c : ℝ} (f : Source s c h) [NeZero h]

def prefixOf (n : ℕ) (p : Word64 × Word64) : Words64 n :=
  fun i ↦ if i.val = 0 then p.1 else p.2

theorem prefix_law (h : ℕ) : Words.Balanced (prefixOf (stepWords h)) := by
  by_cases hh : 2^21 < h
  · rw [stepWords, ite_eq_left hh]
    have he : prefixOf 2 = (finTwoArrowEquiv Word64).symm := by
      funext p i
      fin_cases i <;> rfl
    rw [he]
    exact Words.Balanced.equiv _
  · rw [stepWords, ite_eq_right hh]
    have he : prefixOf 1 = (Equiv.funUnique (Fin 1) Word64).symm ∘ Prod.fst := by
      funext p i
      fin_cases i
      rfl
    rw [he]
    exact (Words.Balanced.equiv _).comp Words.Balanced.fst

def firstWord {h : ℕ} (v : Words64 (stepWords h)) := v ⟨0, by unfold stepWords; split <;> decide⟩

def extraWord {h : ℕ} (v : Words64 (stepWords h)) :=
  if e : 2^21 < h then v ⟨1, by rw [stepWords, ite_eq_left e]; decide⟩ else 0

omit [NeZero h] in
/-- The suffix can change a decision only at a tie. -/
theorem flagged_same (x : Head h) (a b : ComparisonCoin) (he : highBits a = highBits b) :
    (flagged f x a).2 = (flagged f x b).2 ∧
      ((flagged f x a).2 = false → (flagged f x a).1 = (flagged f x b).1) := by
  unfold flagged
  rw [he]
  cases bucket x.1 with
  | none => exact ⟨rfl, fun _ ↦ rfl⟩
  | some i =>
    simp only
    cases (f.data (candidate ⌊c⌋ h i x.2.1 x.2.2)).test i.val (highBits b) <;> simp

def request (v : Words64 (stepWords h)) : Request :=
  let sample := fun suffix ↦ Double.PTX.read f (firstWord v, extraWord v, triple suffix)
  let preview := sample 0
  if preview.2 then .tie (fun r ↦ (sample r).1) else .now preview.1

theorem request_result (hf : Double.PTX.Supported f) (v : Words64 (stepWords h)) (w : Words64 3) :
    (request f v).result w = wordStep f (firstWord v, extraWord v, triple w) := by
  simp only [request, Double.PTX.read_eq hf]
  let d := fun r ↦ decode h (firstWord v, extraWord v, triple r)
  have he : highBits (d 0).2.2.2 = highBits (d w).2.2.2 := by
    apply Fin.ext
    exact (decode_prefix (h := h) (firstWord v) (extraWord v)
      (triple 0).1 (triple 0).2.1 (triple 0).2.2).trans (decode_prefix (h := h)
        (firstWord v) (extraWord v) (triple w).1 (triple w).2.1 (triple w).2.2).symm
  let g := fun r ↦ wordStep f (firstWord v, extraWord v, triple r)
  have hs : (g 0).2 = (g w).2 ∧ ((g 0).2 = false → (g 0).1 = (g w).1) :=
    flagged_same f ((pack h).symm (d 0)).1 _ _ he
  change (if (g 0).2 then Request.tie (fun r ↦ (g r).1) else .now (g 0).1).result w = g w
  cases eq : (g 0).2 with
  | false => exact Prod.ext (hs.2 eq) (eq.symm.trans hs.1)
  | true => exact Prod.ext rfl (eq.symm.trans hs.1)

theorem request_prefix (hf : Double.PTX.Supported f) (r e : Word64) (w : Words64 3) :
    (request f (prefixOf (stepWords h) (r,e))).result w = wordStep f (r,e,triple w) := by
  rw [request_result f hf]
  by_cases hh : 2^21 < h
  · simp only [extraWord, hh, ↓reduceDIte]
    rfl
  · simp only [extraWord, hh, ↓reduceDIte]
    change wordStep f (r,0,triple w) = _
    unfold wordStep
    rw [decode_extra (h := h) r 0 (triple w).1 (triple w).2.1 (triple w).2.2
      (not_lt.mp hh) e]

theorem request_law (hf : Double.PTX.Supported f) : trialLaw (request f) = marked f := by
  let join : (Word64 × Word64) × Words64 3 ≃ ProposalWords :=
    (Equiv.prodCongr (Equiv.refl _) triple).trans (Equiv.prodAssoc _ _ _)
  have hp : (PMF.uniformOfFintype (Word64 × Word64)).map (prefixOf (stepWords h)) =
      PMF.uniformOfFintype (Words64 (stepWords h)) := prefix_law h
  rw [← wordLaw_eq, trialLaw, ← hp, PMF.bind_map, wordLaw,
    ← PMF.uniformOfFintype_map_equiv join, PMF.map_comp,
    ← PMF.uniformOfFintype_prod (Word64 × Word64) (Words64 3), PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext x
  rw [PMF.map_comp, Function.comp_apply, Request.law]
  exact congrArg (fun y ↦ (PMF.uniformOfFintype (Words64 3)).map y)
    (funext (request_prefix f hf x.1 x.2))

end Geometric

end
end SigabaNeo.Lattices.GPU.Trapdoor
