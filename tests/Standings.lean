import SigabaNeo.Standings

open SigabaNeo

variable {P : Primitive} {R : Registry} [Fintype P.PropIndex]
variable (κ : Nat) (order : List String) {x y : List Nat}

/-- The eligible implementation with the better circuit score ranks first even when submitted last. -/
example (H : R.Strength) (a b : CheckedSubmission P R)
    (ha : a.submission.Valid H) (hb : b.submission.Valid H)
    (sa : a.submission.score κ order = some x) (sb : b.submission.score κ order = some y)
    (h : y < x) :
    (((⟨H, []⟩ : Standings P R).submit a).submit b).ranked κ order = [b, a] := by
  simp [Standings.submit, Standings.ranked, rankSubmissions, eligibleSubmissions, byScore, ha, hb, sa, sb, not_le_of_gt h]

/-- A proof of Spec remains stored when the current strengths exclude its premises. -/
example (H : R.Strength) (a : CheckedSubmission P R) (ha : ¬ a.submission.Valid H) :
    ((⟨H, []⟩ : Standings P R).submit a).ranked κ order = [] := by
  simp [Standings.submit, Standings.ranked, rankSubmissions, eligibleSubmissions, byScore, ha]

/-- Two registries supply independent strengths for one primitive's leaderboard. -/
example {S : Registry} (H : R.Strength) (K : S.Strength)
    (a : CheckedSubmission P R) (b : CheckedSubmission P S)
    (ha : a.submission.Valid H) (hb : b.submission.Valid K)
    (sa : a.submission.score κ order = some x) (sb : b.submission.score κ order = some y)
    (h : y < x) :
    Standings.rankedTogether (P := P) [⟨R, ⟨H, [a]⟩⟩, ⟨S, ⟨K, [b]⟩⟩] κ order =
      [⟨S, b⟩, ⟨R, a⟩] := by
  simp [Standings.rankedTogether, eligibleSubmissions, byScore, ha, hb, sa, sb, not_le_of_gt h]

example {S : Registry} (H : R.Strength) (K : S.Strength)
    (a : CheckedSubmission P R) (b : CheckedSubmission P S)
    (ha : ¬ a.submission.Valid H) (hb : b.submission.Valid K)
    (sb : b.submission.score κ order = some y) :
    Standings.rankedTogether (P := P) [⟨R, ⟨H, [a]⟩⟩, ⟨S, ⟨K, [b]⟩⟩] κ order = [⟨S, b⟩] := by
  simp [Standings.rankedTogether, eligibleSubmissions, byScore, ha, hb, sb]

#guard byScore (fun n => if n = 0 then none else some [n % 2]) [3,2,1,0,4] == [2,4,3,1]
#guard byScore (fun n : Nat => some [n,10^100 - n]) [2,1] == [1,2]
