import SigabaNeo.Standings

open SigabaNeo

variable {P : Primitive} {R : Registry} [Fintype P.PropIndex]

/-- The cheaper eligible implementation ranks first even when submitted last. -/
example (H : R.Strength) (a b : CheckedSubmission P R)
    (ha : a.submission.Valid H) (hb : b.submission.Valid H)
    (h : b.submission.N < a.submission.N) :
    (((⟨H, []⟩ : Standings P R).submit a).submit b).ranked = [b, a] := by
  simp [Standings.submit, Standings.ranked, rankSubmissions, eligibleSubmissions, ha, hb, not_le_of_gt h]

/-- A proof of Spec remains stored when the current strengths exclude its premises. -/
example (H : R.Strength) (a : CheckedSubmission P R) (ha : ¬ a.submission.Valid H) :
    ((⟨H, []⟩ : Standings P R).submit a).ranked = [] := by
  simp [Standings.submit, Standings.ranked, rankSubmissions, eligibleSubmissions, ha]

/-- A bounded implementation cannot certify an inflated growing rate. -/
example (u : Submission P R) (t : Growth) (hN : u.N = (t : CostRate))
    (K : ℕ) (hK : ∀ n, P.cost n (u.impl n) ≤ K) : ¬ Spec P R u := by
  intro hs
  have h := hs.2
  rw [hN] at h
  exact (show TightCost _ t from h).not_bounded K (Filter.Eventually.of_forall hK)

/-- Two registries supply independent strengths for one primitive's leaderboard. -/
example {S : Registry} (H : R.Strength) (K : S.Strength)
    (a : CheckedSubmission P R) (b : CheckedSubmission P S)
    (ha : a.submission.Valid H) (hb : b.submission.Valid K)
    (h : b.submission.N < a.submission.N) :
    Standings.rankedTogether (P := P) [⟨R, ⟨H, [a]⟩⟩, ⟨S, ⟨K, [b]⟩⟩] =
      [⟨S, b⟩, ⟨R, a⟩] := by
  simp [Standings.rankedTogether, eligibleSubmissions, ha, hb, not_le_of_gt h]

example {S : Registry} (H : R.Strength) (K : S.Strength)
    (a : CheckedSubmission P R) (b : CheckedSubmission P S)
    (ha : ¬ a.submission.Valid H) (hb : b.submission.Valid K) :
    Standings.rankedTogether (P := P) [⟨R, ⟨H, [a]⟩⟩, ⟨S, ⟨K, [b]⟩⟩] = [⟨S, b⟩] := by
  simp [Standings.rankedTogether, eligibleSubmissions, ha, hb]
