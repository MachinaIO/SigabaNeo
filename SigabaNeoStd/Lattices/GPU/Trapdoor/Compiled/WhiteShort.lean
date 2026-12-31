import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteTrace

/-!
# Every row of the white grid is short

A warp stores candidate values and zeros only. The bound therefore holds for the whole
row of every trace, including a trace that ends with the failure flag. The later
launches read the draw buffer before the status is checked, so they need the bound in
that case as well.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric

set_option maxRecDepth 8192

/-- The proposal bound of the profile with base two is `2^25`. -/
theorem short_eq : 8 * Profile.S 2 = (2^25 : ℝ) := by
  rw [Geometric.white_eq 2,Candidate.white_half]
  norm_num

/-- An integer of magnitude at most `2^25` fits the proposal bound. -/
theorem short_of_abs {z : ℤ} (h : |z| ≤ 2^25) : |(z : ℝ)| ≤ 8 * Profile.S 2 := by
  rw [short_eq,← Int.cast_abs]
  exact_mod_cast h

namespace Round

/-- Every value that a ballot accepts is a candidate value. -/
theorem values_bound (a : Round) {z : ℤ} (h : z ∈ a.values) : |z| ≤ 2^25 := by
  obtain ⟨i,_,e⟩ := List.mem_filterMap.mp h
  rw [a.reply i,Trial.output] at e
  split at e
  · cases e
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Candidate.valueOf_bound _
  · cases e

/-- A trace fixes every coordinate from `a.made` on to a candidate value or to zero. -/
theorem Trace.bound {a : Round} {bad : Bool} {out : ℕ → ℤ} (h : Trace a bad out) :
    ∀ i, a.made ≤ i → i < 128 → |out i| ≤ 2^25 := by
  have zero : |(0 : ℤ)| ≤ 2^25 := by decide
  have ballot {a : Round} {out : ℕ → ℤ} (values : a.Matches out) (i : ℕ) (lo : a.made ≤ i)
      (hi : i < a.count) (top : i < 128) : |out i| ≤ 2^25 := by
    have len : i - a.made < a.values.length := by unfold count at hi; omega
    have e := values (i-a.made) len (by omega)
    rw [show a.made+(i-a.made) = i by omega] at e
    rw [e]
    exact a.values_bound (List.getElem_mem len)
  induction h with
  | «over» _ z => exact fun i lo top => (z i lo top).symm ▸ zero
  | full _ done values => exact fun i lo top => ballot values i lo (by omega) top
  | @last b _ _ _ _ values z =>
    intro i lo top
    by_cases hi : i < b.count
    · exact ballot values i lo hi top
    · exact (z i (by omega) top).symm ▸ zero
  | @more b _ _ _ _ _ values _ ih =>
    intro i lo top
    by_cases hi : i < b.count
    · exact ballot values i lo hi top
    · exact ih i (Nat.le_of_not_lt hi) top

/-- The whole row of a warp is short, whether or not the warp fails. -/
theorem Trace.short {f : Tape} {k : ℕ} {bad : Bool} {out : ℕ → ℤ}
    (h : Trace ⟨f,k,0,0,0⟩ bad out) {i : ℕ} (hi : i < 128) :
    |(out i : ℝ)| ≤ 8 * Profile.S 2 :=
  short_of_abs (h.bound i (Nat.zero_le _) hi)

end Round

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
