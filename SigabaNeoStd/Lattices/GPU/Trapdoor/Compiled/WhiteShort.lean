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

/-- The proposal bound of a radix with shift `sh` is `2^(25+sh)`. -/
theorem short_eq {b : ℕ} (hb : 2 ≤ b) :
    8 * Profile.S b = (2^(25+Decision.shift b) : ℝ) := by
  rw [Geometric.white_eq b,Candidate.half_eq hb,show 25+Decision.shift b =
    (21+Decision.shift b)+4 by omega,pow_add]
  push_cast
  ring

/-- An integer of magnitude at most `2^(25+sh)` fits the proposal bound. -/
theorem short_of_abs {b : ℕ} (hb : 2 ≤ b) {z : ℤ} (h : |z| ≤ 2^(25+Decision.shift b)) :
    |(z : ℝ)| ≤ 8 * Profile.S b := by
  rw [short_eq hb,← Int.cast_abs]
  exact_mod_cast h

namespace Round

variable {p : Entry.Params}

/-- Every value that a ballot accepts is a candidate value. -/
theorem values_bound (a : Round p) {z : ℤ} (h : z ∈ a.values) : |z| ≤ 2^(25+p.shift) := by
  obtain ⟨i,_,e⟩ := List.mem_filterMap.mp h
  rw [a.reply i,Trial.output] at e
  split at e
  · cases e
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Candidate.valueOf_bound _ _ _
  · cases e

/-- A trace fixes every coordinate from `a.made` on to a candidate value or to zero. -/
theorem Trace.bound {a : Round p} {bad : Bool} {out : ℕ → ℤ} (h : Trace a bad out) :
    ∀ i, a.made ≤ i → i < 128 → |out i| ≤ 2^(25+p.shift) := by
  have zero : |(0 : ℤ)| ≤ 2^(25+p.shift) := by
    rw [abs_zero]
    positivity
  have ballot {a : Round p} {out : ℕ → ℤ} (values : a.Matches out) (i : ℕ)
      (lo : a.made ≤ i) (hi : i < a.count) (top : i < 128) : |out i| ≤ 2^(25+p.shift) := by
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
theorem Trace.short (hb : 2 ≤ p.base) {f : Tape} {k : ℕ} {bad : Bool} {out : ℕ → ℤ}
    (h : Trace (p := p) ⟨f,k,0,0,0⟩ bad out) {i : ℕ} (hi : i < 128) :
    |(out i : ℝ)| ≤ 8 * Profile.S p.base :=
  short_of_abs hb (h.bound i (Nat.zero_le _) hi)

end Round

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
