import SigabaNeoStd.Circuit.Asymptotic.Terms

/-! Normalize exact NAND counts into a sum of ordinary bases and named powers. -/

namespace SigabaNeo.Circuit.Asymptotic.Key

private def closed (e : Size) : Option Key :=
  if e.vars.isEmpty then e.asymptoticKey.map ofNormal else none

private def symbol (x : String) (r : Rate) : Key := [toLex (Factor.parameter x r, 1)]

/-- The inspector needs only the public names and rates. Neither a compiler
nor the evaluator of a submitted parameter is run by this operation. -/
def normalize (rates : List (String × Rate)) :
    {i : Size.Kind} → [Fact (i = .exact)] → Size i → Option Key
  | _, _, .add a b => do return merge (← normalize rates a) (← normalize rates b)
  | _, _, .mul a b => do
    return Sparse.multiply Factor.combine (← normalize rates a) (← normalize rates b)
  | _, _, .var x => (rates.lookup x).map (symbol x)
  | _, _, e@(.const _) | _, _, e@(.kappa) | _, _, e@(.clog2 _)
  | _, _, e@(.pow2 _) | _, _, e@(.nthRoot _ _) => closed e
  | _, h, .exponential .. => nomatch h.out

variable {p : NandParameters}

private theorem closed_sound {e : Size} {xs : Key} (h : closed e = some xs) :
    Valid p xs ∧ ∀ k, eval p k xs = e.eval k (p.value k) := by
  unfold closed at h
  split at h
  · next he =>
      obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hv, hc⟩ := Size.asymptoticKey_sound hy
      refine ⟨ofNormal_valid p hv, fun k => ?_⟩
      rw [ofNormal_eval, hc]
      exact (Size.evalNat_sound (e := e) (κ := k) (n := e.evalK k)
        (by simp [Size.evalNat, he]) (p.value k)).symm
  · contradiction

theorem normalize_sound {e : Size} {xs : Key} (h : normalize p.rates e = some xs) :
    Valid p xs ∧ ∀ k, eval p k xs = e.eval k (p.value k) := by
  induction e generalizing xs with
  | const _ | kappa | clog2 _ | pow2 _ | nthRoot _ _ =>
    rw [normalize] at h
    exact closed_sound h
  | var x =>
    rw [normalize] at h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨⟨Factor.parameter_accurate hr, Nat.one_pos, by simp, trivial⟩, fun k => by
      simp only [symbol, eval, Sparse.sum, ofLex_toLex, Factor.parameter_eval, one_mul,
        Nat.add_zero, Size.eval]⟩
  | add a b ha hb =>
    simp only [normalize, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨u, hu, v, hv, rfl⟩ := h
    obtain ⟨ou, eu⟩ := ha hu
    obtain ⟨ov, ev⟩ := hb hv
    refine ⟨ou.merge ov, fun k => ?_⟩
    exact (Sparse.sum_merge _ _ _).trans (congrArg₂ (· + ·) (eu k) (ev k))
  | mul a b ha hb =>
    simp only [normalize, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨u, hu, v, hv, rfl⟩ := h
    obtain ⟨ou, eu⟩ := ha hu
    obtain ⟨ov, ev⟩ := hb hv
    refine ⟨Sparse.good_multiply (α := Factor) (P := Factor.Accurate p)
      (combine := Factor.combine) Factor.Accurate.combine ou ov, fun k => ?_⟩
    exact (Sparse.sum_multiply _ (Factor.eval_combine p k) u v).trans
      (congrArg₂ (· * ·) (eu k) (ev k))

end SigabaNeo.Circuit.Asymptotic.Key
