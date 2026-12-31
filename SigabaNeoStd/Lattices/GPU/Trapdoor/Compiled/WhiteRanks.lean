import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteBatch

/-!
# Output ranks of one ballot of white lanes

A ballot compacts the accepted values of its 32 lanes in lane order. The slot of an
accepting lane is the number of accepting lanes before it. This file states that rule as
facts about `rank`, `valuesBelow` and `values`. The facts about `rank` hold for any flag,
so the same lemmas serve the triple offsets of the tied lanes.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Batch

open SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric

/-- Lane `i` accepts a value. -/
def votes (r : ℕ → Request) (u : ℕ → Words64 3) (i : ℕ) : Bool := (reply r u i).isSome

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

section Values

variable {r : ℕ → Request} {u : ℕ → Words64 3} {i j m : ℕ} {z : ℤ}

theorem votes_of_reply (h : reply r u i = some z) : votes r u i = true := by
  rw [votes, h]
  rfl

theorem reply_of_votes (h : votes r u i = true) : ∃ z, reply r u i = some z :=
  Option.isSome_iff_exists.mp h

/-- The compacted prefix has one entry for each accepting lane. -/
theorem length_valuesBelow (r : ℕ → Request) (u : ℕ → Words64 3) (j : ℕ) :
    (valuesBelow r u j).length = rank (votes r u) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [valuesBelow_succ, List.length_append, ih, rank_succ, votes]
    cases reply r u j <;> rfl

/-- The compacted ballot has one entry for each accepting lane. -/
theorem length_values (r : ℕ → Request) (u : ℕ → Words64 3) :
    (values r u).length = rank (votes r u) 32 :=
  length_valuesBelow r u 32

/-- The slot of an accepting lane lies inside the compacted prefix. -/
theorem rank_lt_length_valuesBelow (h : reply r u i = some z) (hi : i < j) :
    rank (votes r u) i < (valuesBelow r u j).length := by
  rw [length_valuesBelow]
  exact rank_lt_rank (votes_of_reply h) hi

/-- An accepting lane writes its value at its rank. -/
theorem getElem?_valuesBelow (h : reply r u i = some z) (hi : i < j) :
    (valuesBelow r u j)[rank (votes r u) i]? = some z := by
  induction j with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ j ih =>
    rw [valuesBelow_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [List.getElem?_append_left (rank_lt_length_valuesBelow h hlt)]
      exact ih hlt
    · rw [List.getElem?_append_right (Nat.le_of_eq (length_valuesBelow r u i)),
        length_valuesBelow, Nat.sub_self, h]
      rfl

/-- An accepting lane writes its value at its rank. -/
theorem getElem_valuesBelow (h : reply r u i = some z) (hi : i < j) :
    (valuesBelow r u j)[rank (votes r u) i]'(rank_lt_length_valuesBelow h hi) = z :=
  Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (getElem?_valuesBelow h hi))

/-- The slot of an accepting lane lies inside the compacted ballot. -/
theorem rank_lt_length_values (h : reply r u i = some z) (hi : i < 32) :
    rank (votes r u) i < (values r u).length :=
  rank_lt_length_valuesBelow h hi

/-- An accepting lane of the ballot writes its value at its rank. -/
theorem getElem?_values (h : reply r u i = some z) (hi : i < 32) :
    (values r u)[rank (votes r u) i]? = some z :=
  getElem?_valuesBelow h hi

/-- An accepting lane of the ballot writes its value at its rank. -/
theorem getElem_values (h : reply r u i = some z) (hi : i < 32) :
    (values r u)[rank (votes r u) i]'(rank_lt_length_values h hi) = z :=
  getElem_valuesBelow h hi

/-- Every entry of the compacted prefix comes from exactly one accepting lane, the one
whose rank is the index of the entry. -/
theorem existsUnique_lane_valuesBelow (h : m < (valuesBelow r u j).length) :
    ∃! i, i < j ∧ reply r u i = some (valuesBelow r u j)[m] ∧ rank (votes r u) i = m := by
  obtain ⟨i, hi, hgi, hri⟩ := exists_rank_eq (by rw [← length_valuesBelow]; exact h)
  obtain ⟨z, hz⟩ := reply_of_votes hgi
  have hm : (valuesBelow r u j)[m] = z := by
    subst hri
    exact getElem_valuesBelow hz hi
  exact ⟨i, ⟨hi, by rw [hm, hz], hri⟩, fun i' ⟨_, hz', hri'⟩ ↦
    rank_injective (votes_of_reply hz') hgi (hri'.trans hri.symm)⟩

/-- Every entry of the compacted ballot comes from exactly one accepting lane, the one
whose rank is the index of the entry. -/
theorem existsUnique_lane_values (h : m < (values r u).length) :
    ∃! i, i < 32 ∧ reply r u i = some (values r u)[m] ∧ rank (votes r u) i = m :=
  existsUnique_lane_valuesBelow h

/-- A lane that accepts nothing leaves the compacted prefix unchanged. -/
theorem valuesBelow_succ_of_none (h : reply r u j = none) :
    valuesBelow r u (j+1) = valuesBelow r u j := by
  rw [valuesBelow_succ, h]
  exact List.append_nil _

/-- An accepting lane appends its value to the compacted prefix. -/
theorem valuesBelow_succ_of_some (h : reply r u j = some z) :
    valuesBelow r u (j+1) = valuesBelow r u j ++ [z] := by
  rw [valuesBelow_succ, h]
  rfl

end Values

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Batch
