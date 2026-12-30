import SigabaNeoStd.Circuit.Asymptotic

open SigabaNeo

variable {P : Primitive} {R : Registry} [Fintype P.PropIndex]
variable (order : List String) {x y : List Circuit.Asymptotic.Key}

/-- A better certified cost ranks first even when submitted last. -/
example (H : R.Strength) (a b : CheckedSubmission P R)
    (ha : a.submission.Valid H) (hb : b.submission.Valid H)
    (evidence : ∀ e ∈ [a, b], Option e.submission.NandCosts)
    (ca : a.submission.NandCosts) (cb : b.submission.NandCosts)
    (ea : evidence a (by simp) = some ca) (eb : evidence b (by simp) = some cb)
    (sa : a.submission.score ca order = some x) (sb : b.submission.score cb order = some y)
    (h : y < x)
    (hc : Circuit.Asymptotic.Key.before y x = true) :
    (((⟨H, []⟩ : Standings P R).submit a).submit b).ranked order evidence = some [b, a] := by
  simp [Standings.submit, Standings.ranked, rankSubmissions, certifiedScores, Circuit.certifiedOrder,
    List.attach_cons, ha, hb, ea, eb, sa, sb, not_le_of_gt h, hc]

/-- A proof of Spec remains stored when the current strengths exclude its premises. -/
example (H : R.Strength) (a : CheckedSubmission P R) (ha : ¬ a.submission.Valid H)
    (evidence : ∀ e ∈ [a], Option e.submission.NandCosts) :
    ((⟨H, []⟩ : Standings P R).submit a).ranked order evidence = some [] := by
  simp [Standings.submit, Standings.ranked, rankSubmissions, certifiedScores, Circuit.certifiedOrder, List.attach_cons, ha]

example (H : R.Strength) (a : CheckedSubmission P R) :
    ((⟨H, []⟩ : Standings P R).submit a).ranked (params := .empty) order (fun _ _ ↦ none) = some [] := by
  simp [Standings.submit, Standings.ranked, rankSubmissions, certifiedScores, Circuit.certifiedOrder]

section
variable {S : Registry} (H : R.Strength) (K : S.Strength)
    (a : CheckedSubmission P R) (b : CheckedSubmission P S)

private def boards : List ((r : Registry) × Standings P r) :=
  [⟨R, ⟨H, [a]⟩⟩, ⟨S, ⟨K, [b]⟩⟩]

variable (costs : ∀ board ∈ boards H K a b, ∀ e ∈ board.2.entries, Option e.submission.NandCosts)
    (ca : a.submission.NandCosts) (cb : b.submission.NandCosts)
    (ea : costs ⟨R, ⟨H, [a]⟩⟩ (by simp [boards]) a (by simp) = some ca)
    (eb : costs ⟨S, ⟨K, [b]⟩⟩ (by simp [boards]) b (by simp) = some cb)
    (sa : a.submission.score ca order = some x) (sb : b.submission.score cb order = some y)

include ea eb sa sb in
example (ha : a.submission.Valid H) (hb : b.submission.Valid K) (h : y < x)
    (hc : Circuit.Asymptotic.Key.before y x = true) :
    Standings.rankedTogether (boards H K a b) order costs = some [⟨S, b⟩, ⟨R, a⟩] := by
  simp [Standings.rankedTogether, boards, certifiedScores, Circuit.certifiedOrder, List.attach_cons, ha, hb, ea, eb,
    sa, sb, not_le_of_gt h, hc]

include eb sb in
example (ha : ¬ a.submission.Valid H) (hb : b.submission.Valid K) :
    Standings.rankedTogether (boards H K a b) order costs = some [⟨S, b⟩] := by
  simp [Standings.rankedTogether, boards, certifiedScores, Circuit.certifiedOrder, List.attach_cons, ha, hb, eb, sb]

include ea eb sa sb in
example (ha : a.submission.Valid H) (hb : b.submission.Valid K) (h : x = y) :
    Standings.rankedTogether (boards H K a b) order costs = some [⟨R, a⟩, ⟨S, b⟩] := by
  simp [Standings.rankedTogether, boards, certifiedScores, Circuit.certifiedOrder, List.attach_cons, ha, hb, ea, eb,
    sa, sb, h]
end
