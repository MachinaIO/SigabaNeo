import PE.ExpLUT.Practical.Reliability.CalendarRead

/-! Ascending exponents agree with the sorted automorphism indices used in the finite protocol. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape

/-- Enumeration in `calendar::helpers`. -/
def exponents := (List.range' 1 255).filter fun i =>
  decide (i < 16 ∨ 240 < i ∨ i % 16 = 0)

def rankOf (e : ℕ) := exponents.idxOf e

def automorphism (e : ℕ) := 1+256*e

theorem generator (e : ℕ) :
    257^e % 65536 = (1+256*e) % 65536 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [pow_succ,Nat.mul_mod,ih,← Nat.mul_mod,
      show (1+256*e)*257 = 65536*e+(1+256*(e+1)) by ring,Nat.mul_add_mod]

theorem indices : calendar.helperIndices = exponents.map automorphism := by
  let unsorted := calendar.helperExponents.map
    (fun e => calendar.generator ^ e % (2*calendar.n))
  have perm : unsorted.Perm (exponents.map automorphism) := by
    unfold unsorted
    decide +kernel
  have hsort : (exponents.map automorphism).Pairwise (· ≤ ·) := by decide +kernel
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
    (List.pairwise_mergeSort' (· ≤ ·) unsorted) hsort ((List.mergeSort_perm _ _).trans perm)

theorem count : calendar.helperIndices.length = 45 := by
  rw [indices,List.length_map]
  decide +kernel

theorem indexOf (e : ℕ) : calendar.helperIndices.idxOf (automorphism e) = rankOf e := by
  rw [indices,rankOf]
  have aux (l : List ℕ) : (l.map automorphism).idxOf (automorphism e) = l.idxOf e := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : x = e
      · subst x; simp
      · have hne : automorphism x ≠ automorphism e := by unfold automorphism; omega
        simp [hx,hne,ih]
  exact aux _

theorem group_index (e : ℕ) (h : e ∈ exponents) :
    calendar.generator^e % (2*calendar.n) = automorphism e ∧
    rankOf e < 45 := by
  have h₁ := (List.mem_range'_1.mp (List.mem_filter.mp h).1).2
  have h₂ : exponents.length = 45 := by decide +kernel
  refine ⟨?_,h₂ ▸ List.idxOf_lt_length_iff.mpr h⟩
  change 257^e % 65536 = 1+256*e
  rw [generator,Nat.mod_eq_of_lt (by omega : 1+256*e < 65536)]

theorem helper_column (e : ℕ) (h : e ∈ exponents) (j : Fin 60) :
    FinitePE.base calendar (calendar.generator^e % (2*calendar.n)) j.val =
      rankOf e * 60 + j.val := by
  rw [FinitePE.base,(group_index e h).1,indexOf]
  rfl

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
