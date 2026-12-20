import SigabaNeo.Standings

open SigabaNeo

variable {P : Primitive} {R : Registry} [Fintype P.PropIndex]

/-- The cheaper eligible implementation ranks first even when submitted last. -/
example (H : R.Strength) (a b : CheckedSubmission P R)
    (ha : a.submission.Valid H) (hb : b.submission.Valid H)
    (h : b.submission.maxCost < a.submission.maxCost) :
    (((⟨H, []⟩ : Standings P R).submit a).submit b).ranked = [b, a] := by
  simp [Standings.submit, Standings.ranked, rankSubmissions, eligibleSubmissions, ha, hb, not_le_of_gt h]

/-- A proof of Spec remains stored when the current strengths exclude its premises. -/
example (H : R.Strength) (a : CheckedSubmission P R) (ha : ¬ a.submission.Valid H) :
    ((⟨H, []⟩ : Standings P R).submit a).ranked = [] := by
  simp [Standings.submit, Standings.ranked, rankSubmissions, eligibleSubmissions, ha]

/-- A bounded algorithm cannot certify an inflated growing cost. -/
example (u : Submission P R) (a : P.Alg) (t : Growth) (hN : u.cost a = (t : CostRate))
    (K : ℕ) (hK : ∀ n, u.algCost a n ≤ K) : ¬ Spec P R u := by
  intro hs
  have h := hs.2 a
  rw [hN] at h
  exact (show TightCost _ t from h).not_bounded K (Filter.Eventually.of_forall hK)

/-- Two registries supply independent strengths for one primitive's leaderboard. -/
example {S : Registry} (H : R.Strength) (K : S.Strength)
    (a : CheckedSubmission P R) (b : CheckedSubmission P S)
    (ha : a.submission.Valid H) (hb : b.submission.Valid K)
    (h : b.submission.maxCost < a.submission.maxCost) :
    Standings.rankedTogether (P := P) [⟨R, ⟨H, [a]⟩⟩, ⟨S, ⟨K, [b]⟩⟩] =
      [⟨S, b⟩, ⟨R, a⟩] := by
  simp [Standings.rankedTogether, eligibleSubmissions, ha, hb, not_le_of_gt h]

example {S : Registry} (H : R.Strength) (K : S.Strength)
    (a : CheckedSubmission P R) (b : CheckedSubmission P S)
    (ha : ¬ a.submission.Valid H) (hb : b.submission.Valid K) :
    Standings.rankedTogether (P := P) [⟨R, ⟨H, [a]⟩⟩, ⟨S, ⟨K, [b]⟩⟩] = [⟨S, b⟩] := by
  simp [Standings.rankedTogether, eligibleSubmissions, ha, hb]
