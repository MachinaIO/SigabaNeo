import SigabaNeoStd.Machines.ComponentMachine.Time
import SigabaNeoStd.Machines.ComponentMachine.Words.Cond

/-!
# Length and time bounds used by the monomial machines
-/

namespace SigabaNeo.ComponentMachines.Monomial

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

variable {k : ℕ}

/-! ### Lengths -/

theorem le_lenBound : ∀ (p : Prog k) (L : ℕ), L ≤ lenBound p L
  | .prim _, L => Nat.le_add_right _ _
  | .coin _, L => Nat.le_succ _
  | .seq p q, L => (le_lenBound p L).trans (le_lenBound q _)
  | .ifBlank _ p _, L => (le_lenBound p L).trans (le_max_left _ _)
  | .ifBit _ p _, L => (le_lenBound p L).trans (le_max_left _ _)
  | .loop _ body, L => by
    have := le_iterMax (lenBound body) (L := L) (j := 0) (Nat.zero_le _)
    simpa [lenBound] using this

theorem maxLe_mono {M M' : ℕ} (hm : M ≤ M') : ∀ {p : Prog k} {s : Store k}, MaxLe M p s →
    MaxLe M' p s
  | .prim _, _, h => le_trans h hm
  | .coin _, _, h => le_trans h hm
  | .seq _ _, _, h => ⟨maxLe_mono hm h.1, maxLe_mono hm h.2⟩
  | .ifBlank i _ _, s, h => by
    simp only [MaxLe] at h ⊢; split_ifs at h ⊢ <;> exact maxLe_mono hm h
  | .ifBit i _ _, s, h => by
    simp only [MaxLe] at h ⊢; split_ifs at h ⊢ <;> exact maxLe_mono hm h
  | .loop _ _, _, h => fun j hj => ⟨(h j hj).1.trans hm, maxLe_mono hm (h j hj).2⟩

theorem maxLen_iterate_le (i : Fin k) (body : Prog k) (hc : body.CoinFree) (s : Store k) {L : ℕ}
    (hs : maxLen s ≤ L) : ∀ j, maxLen ((roundStep i body)^[j] s) ≤ (lenBound body)^[j] L
  | 0 => hs
  | j + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', roundStep]
    exact maxLen_run_le body hc ((maxLen_tailAt i _).trans (maxLen_iterate_le i body hc s hs j))

/-- **A coin-free program keeps every intermediate word within its length bound.** -/
theorem maxLe_lenBound : ∀ (p : Prog k), p.CoinFree → ∀ (L : ℕ) (s : Store k), maxLen s ≤ L →
    MaxLe (lenBound p L) p s
  | .prim _, _, L, s, hs => hs.trans (Nat.le_add_right _ _)
  | .coin _, _, L, s, hs => hs.trans (Nat.le_succ _)
  | .seq p q, hc, L, s, hs => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    exact ⟨maxLe_mono (le_lenBound q _) (maxLe_lenBound p hc.1 L s hs),
      maxLe_lenBound q hc.2 _ _ (maxLen_run_le p hc.1 hs)⟩
  | .ifBlank i p q, hc, L, s, hs => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    simp only [MaxLe, lenBound]
    split_ifs
    · exact maxLe_mono (le_max_left _ _) (maxLe_lenBound p hc.1 L s hs)
    · exact maxLe_mono (le_max_right _ _) (maxLe_lenBound q hc.2 L s hs)
  | .ifBit i p q, hc, L, s, hs => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    simp only [MaxLe, lenBound]
    split_ifs
    · exact maxLe_mono (le_max_left _ _) (maxLe_lenBound p hc.1 L s hs)
    · exact maxLe_mono (le_max_right _ _) (maxLe_lenBound q hc.2 L s hs)
  | .loop i body, hc, L, s, hs => by
    have hb : body.CoinFree := hc
    intro j hj
    have hjL : j < L := lt_of_lt_of_le hj ((length_le_maxLen s i).trans hs)
    have h1 := maxLen_iterate_le i body hb s hs j
    refine ⟨h1.trans (le_iterMax _ hjL.le), ?_⟩
    have h2 := maxLe_lenBound body hb _ _ ((maxLen_tailAt i _).trans h1)
    refine maxLe_mono ?_ h2
    have := le_iterMax (lenBound body) (L := L) (j := j + 1) (by omega)
    rwa [Function.iterate_succ_apply'] at this

/-- The rounds of a loop whose body lengthens the words by at most `c`. -/
theorem iterMax_le_of_add (g : ℕ → ℕ) (c : ℕ) (hg : ∀ L, g L ≤ L + c) (L : ℕ) :
    iterMax g L ≤ L + c * L := by
  have hit : ∀ j, g^[j] L ≤ L + c * j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have := hg (g^[j] L)
      rw [Nat.mul_succ]; omega
  refine Finset.sup_le fun j hj => ?_
  have := Finset.mem_range.mp hj
  have := hit j
  have : c * j ≤ c * L := Nat.mul_le_mul_left _ (by omega)
  omega

/-- The iterates of a bound that adds at most `c`. -/
theorem iterate_le_of_add (g : ℕ → ℕ) (c : ℕ) (hg : ∀ L, g L ≤ L + c) (L : ℕ) :
    ∀ j, g^[j] L ≤ L + c * j
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    have := hg (g^[j] L)
    have := iterate_le_of_add g c hg L j
    rw [Nat.mul_succ]; omega

theorem lenBound_loop_le (i : Fin k) (body : Prog k) (c : ℕ) (hl : ∀ x, lenBound body x ≤ x + c)
    (L : ℕ) : lenBound (.loop i body) L ≤ L + c * L :=
  iterMax_le_of_add _ c hl L

/-- The time bound of a loop whose body lengthens the words by at most `c` and takes at most
`a x + b` steps on words `x` long. -/
theorem timeBound_loop_le (i : Fin k) (body : Prog k) (c a b : ℕ)
    (hl : ∀ x, lenBound body x ≤ x + c) (ht : ∀ x, timeBound body x ≤ a * x + b) (L : ℕ) :
    timeBound (.loop i body) L ≤ L * ((2 + a) * (L + c * L) + b + 4) + 2 := by
  simp only [timeBound]
  have hs : (Finset.range L).sup (fun j => roundTime (timeBound body) ((lenBound body)^[j] L)) ≤
      (2 + a) * (L + c * L) + b + 3 := by
    refine Finset.sup_le fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    have h1 := iterate_le_of_add _ c hl L j
    have h2 : c * j ≤ c * L := Nat.mul_le_mul_left _ hj.le
    have h3 := ht ((lenBound body)^[j] L)
    have h4 : (2 + a) * (lenBound body)^[j] L ≤ (2 + a) * (L + c * L) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [roundTime]
    nlinarith
  exact Nat.add_le_add_right (Nat.mul_le_mul_left L (by omega)) 2

/-! ### Charged time -/

/-- A loop of one primitive. -/
theorem cnt_loop_prim (M : ℕ) (i : Fin k) (p : Prim k) (s : Store k) :
    cnt M (.loop i (.prim p)) s =
      1 + if s i = [] then 1 else (s i).length * (2 * M + 4 + (2 * (M + p.pad) + 3)) :=
  cnt_loop_const M i _ s fun _ _ => rfl

end SigabaNeo.ComponentMachines.Monomial
