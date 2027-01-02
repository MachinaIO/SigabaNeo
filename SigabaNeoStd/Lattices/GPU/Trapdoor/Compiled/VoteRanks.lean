import SigabaNeoStd.Lattices.GPU.Trapdoor.Ballot

/-! # Ranking and compacting a warp's votes in lane order -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ballot

/-- The number of indices below `i` at which the flag holds. -/
def rank (g : ℕ → Bool) (i : ℕ) : ℕ := ((List.range i).filter g).length

theorem rank_succ (g : ℕ → Bool) (i : ℕ) :
    rank g (i+1) = rank g i + if g i then 1 else 0 := by
  unfold rank
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : g i <;> simp [h]

section Rank

variable {g : ℕ → Bool} {i j m : ℕ}

theorem rank_zero (g : ℕ → Bool) : rank g 0 = 0 := rfl

theorem rank_succ_of_true (h : g i = true) : rank g (i+1) = rank g i + 1 := by
  rw [rank_succ, ite_eq_left h]

theorem rank_succ_of_false (h : g i = false) : rank g (i+1) = rank g i := by
  rw [rank_succ, h]
  rfl

/-- The rank is monotone in the lane index. -/
theorem rank_mono (g : ℕ → Bool) (h : i ≤ j) : rank g i ≤ rank g j := by
  induction j, h using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j _ ih => rw [rank_succ]; omega

/-- The rank grows strictly across a lane whose flag holds. -/
theorem rank_lt_rank (hg : g i = true) (h : i < j) : rank g i < rank g j :=
  Nat.lt_of_lt_of_le (by rw [rank_succ_of_true hg]; omega) (rank_mono g (Nat.succ_le_of_lt h))

/-- At most `j` of the first `j` flags hold. -/
theorem rank_le (g : ℕ → Bool) (j : ℕ) : rank g j ≤ j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => rw [rank_succ]; split <;> omega

/-- The rank depends only on the flags below the index. -/
theorem rank_congr {g' : ℕ → Bool} (h : ∀ i < j, g i = g' i) : rank g j = rank g' j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [rank_succ, rank_succ, ih fun i hi ↦ h i (by omega), h j (by omega)]

/-- Two lanes whose flags hold have different ranks. -/
theorem rank_injective (hi : g i = true) (hj : g j = true) (h : rank g i = rank g j) :
    i = j := by
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_lt (rank_lt_rank hi hlt))
  · exact heq
  · exact absurd h.symm (Nat.ne_of_lt (rank_lt_rank hj hgt))

/-- Every rank below the total belongs to a lane whose flag holds. -/
theorem exists_rank_eq (h : m < rank g j) : ∃ i, i < j ∧ g i = true ∧ rank g i = m := by
  induction j with
  | zero => exact absurd h (Nat.not_lt_zero m)
  | succ j ih =>
    by_cases hm : m < rank g j
    · obtain ⟨i, hi, hgi, hri⟩ := ih hm
      exact ⟨i, by omega, hgi, hri⟩
    · cases hgj : g j with
      | false => rw [rank_succ_of_false hgj] at h; exact absurd h hm
      | true => rw [rank_succ_of_true hgj] at h; exact ⟨j, by omega, hgj, by omega⟩

/-- Every rank below the total belongs to exactly one lane whose flag holds. -/
theorem existsUnique_rank_eq (h : m < rank g j) :
    ∃! i, i < j ∧ g i = true ∧ rank g i = m := by
  obtain ⟨i, hi, hgi, hri⟩ := exists_rank_eq h
  exact ⟨i, ⟨hi, hgi, hri⟩, fun i' ⟨_, hgi', hri'⟩ ↦ rank_injective hgi' hgi (hri'.trans hri.symm)⟩

end Rank


/-- At a rank present in this ballot, return the unique voting lane. -/
def pick (g : ℕ → Bool) (m : ℕ) : ℕ :=
  ((List.range 32).find? fun i => g i && rank g i == m).getD 0

theorem pick_eq {g : ℕ → Bool} {i : ℕ} (hi : i < 32) (hg : g i = true) :
    pick g (rank g i) = i := by
  let p j := g j && rank g j == rank g i
  have some : (List.range 32).find? p ≠ none := by
    rw [Ne,List.find?_eq_none]
    intro h
    simpa [p,hg] using h i (List.mem_range.mpr hi)
  obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp some
  have t := List.find?_some hj
  simp only [p,Bool.and_eq_true,beq_iff_eq] at t
  change ((List.range 32).find? p).getD 0 = _
  rw [hj]
  exact rank_injective t.1 hg t.2

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ballot
