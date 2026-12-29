import SigabaNeoStd.Machines.ComponentMachine.Prog

/-!
# Two-sided bounds on exact running times

Every primitive of the tape language sweeps all tapes, so its cost is `2 (maxLen + pad) + 3`,
where `maxLen` is the length of the longest word at that moment. `cnt M p s` is the exact time
`exactTime p s` with every `maxLen` replaced by the constant `M`; it depends on the store only
through the loop counters and the branch tests.

* `exactTime_le_cnt`: if no word is ever longer than `M` (`MaxLe M p s`, e.g. for a program that
  never lengthens a word, `maxLe_of_noGrow`), then `exactTime p s ≤ cnt M p s`.
* `cnt_le_exactTime`: if some tape `c` that `p` leaves alone holds at least `m` bits, then
  `cnt m p s ≤ exactTime p s` (`maxGe_of_preserves`).
* `cnt_loop_const`: a loop whose rounds all cost `R`.
-/

namespace SigabaNeo.ComponentMachines

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog

variable {k : ℕ}

/-- The exact time with every `maxLen` replaced by `M`. -/
def cnt (M : ℕ) : Prog k → Store k → ℕ
  | prim p, _ => 2 * (M + p.pad) + 3
  | coin _, _ => 2 * M + 4
  | seq p q, s => cnt M p s + cnt M q (run p s)
  | ifBlank i p q, s => 1 + if s i = [] then cnt M p s else cnt M q s
  | ifBit i p q, s => 1 + if hd (s i) = true then cnt M p s else cnt M q s
  | loop i body, s => 1 +
      if s i = [] then 1
      else ∑ j ∈ Finset.range (s i).length,
        ((2 * M + 3 + cnt M body (tailAt i ((roundStep i body)^[j] s))) + 1)

/-- Every intermediate store has words at most `M` long. -/
def MaxLe (M : ℕ) : Prog k → Store k → Prop
  | prim _, s => maxLen s ≤ M
  | coin _, s => maxLen s ≤ M
  | seq p q, s => MaxLe M p s ∧ MaxLe M q (run p s)
  | ifBlank i p q, s => if s i = [] then MaxLe M p s else MaxLe M q s
  | ifBit i p q, s => if hd (s i) = true then MaxLe M p s else MaxLe M q s
  | loop i body, s => ∀ j < (s i).length, maxLen ((roundStep i body)^[j] s) ≤ M ∧
      MaxLe M body (tailAt i ((roundStep i body)^[j] s))

/-- Every intermediate store has a word at least `m` long. -/
def MaxGe (m : ℕ) : Prog k → Store k → Prop
  | prim _, s => m ≤ maxLen s
  | coin _, s => m ≤ maxLen s
  | seq p q, s => MaxGe m p s ∧ MaxGe m q (run p s)
  | ifBlank i p q, s => if s i = [] then MaxGe m p s else MaxGe m q s
  | ifBit i p q, s => if hd (s i) = true then MaxGe m p s else MaxGe m q s
  | loop i body, s => ∀ j < (s i).length, m ≤ maxLen ((roundStep i body)^[j] s) ∧
      MaxGe m body (tailAt i ((roundStep i body)^[j] s))

theorem exactTime_le_cnt {M : ℕ} : ∀ (p : Prog k) (s : Store k), MaxLe M p s →
    exactTime p s ≤ cnt M p s
  | prim p, s, h => by simp only [exactTime, cnt, MaxLe] at h ⊢; omega
  | coin i, s, h => by simp only [exactTime, cnt, MaxLe] at h ⊢; omega
  | seq p q, s, h => by
    simp only [exactTime, cnt, MaxLe] at h ⊢
    exact Nat.add_le_add (exactTime_le_cnt p s h.1) (exactTime_le_cnt q _ h.2)
  | ifBlank i p q, s, h => by
    simp only [exactTime, cnt, MaxLe] at h ⊢
    split_ifs at h ⊢
    · have := exactTime_le_cnt p s h; omega
    · have := exactTime_le_cnt q s h; omega
  | ifBit i p q, s, h => by
    simp only [exactTime, cnt, MaxLe] at h ⊢
    split_ifs at h ⊢
    · have := exactTime_le_cnt p s h; omega
    · have := exactTime_le_cnt q s h; omega
  | loop i body, s, h => by
    rw [exactTime_loop]
    simp only [cnt]
    split_ifs
    · exact le_rfl
    · refine Nat.add_le_add_left (Finset.sum_le_sum fun j hj => ?_) 1
      have hj' := h j (Finset.mem_range.mp hj)
      have := exactTime_le_cnt body _ hj'.2
      omega

theorem cnt_le_exactTime {m : ℕ} : ∀ (p : Prog k) (s : Store k), MaxGe m p s →
    cnt m p s ≤ exactTime p s
  | prim p, s, h => by simp only [exactTime, cnt, MaxGe] at h ⊢; omega
  | coin i, s, h => by simp only [exactTime, cnt, MaxGe] at h ⊢; omega
  | seq p q, s, h => by
    simp only [exactTime, cnt, MaxGe] at h ⊢
    exact Nat.add_le_add (cnt_le_exactTime p s h.1) (cnt_le_exactTime q _ h.2)
  | ifBlank i p q, s, h => by
    simp only [exactTime, cnt, MaxGe] at h ⊢
    split_ifs at h ⊢
    · have := cnt_le_exactTime p s h; omega
    · have := cnt_le_exactTime q s h; omega
  | ifBit i p q, s, h => by
    simp only [exactTime, cnt, MaxGe] at h ⊢
    split_ifs at h ⊢
    · have := cnt_le_exactTime p s h; omega
    · have := cnt_le_exactTime q s h; omega
  | loop i body, s, h => by
    rw [exactTime_loop]
    simp only [cnt]
    split_ifs
    · exact le_rfl
    · refine Nat.add_le_add_left (Finset.sum_le_sum fun j hj => ?_) 1
      have hj' := h j (Finset.mem_range.mp hj)
      have := cnt_le_exactTime body _ hj'.2
      omega

theorem coinFree_of_noGrow : ∀ {p : Prog k}, p.NoGrow → p.CoinFree
  | prim _, _ => rfl
  | coin _, h => absurd h (by simp [NoGrow, noGrowB])
  | seq p q, h => by
    simp only [NoGrow, noGrowB, Bool.and_eq_true] at h
    exact (Bool.and_eq_true _ _).mpr ⟨coinFree_of_noGrow h.1, coinFree_of_noGrow h.2⟩
  | ifBlank _ p q, h => by
    simp only [NoGrow, noGrowB, Bool.and_eq_true] at h
    exact (Bool.and_eq_true _ _).mpr ⟨coinFree_of_noGrow h.1, coinFree_of_noGrow h.2⟩
  | ifBit _ p q, h => by
    simp only [NoGrow, noGrowB, Bool.and_eq_true] at h
    exact (Bool.and_eq_true _ _).mpr ⟨coinFree_of_noGrow h.1, coinFree_of_noGrow h.2⟩
  | loop _ body, h => coinFree_of_noGrow (p := body) h

theorem maxLen_run_noGrow {p : Prog k} (hp : p.NoGrow) (s : Store k) :
    maxLen (run p s) ≤ maxLen s := by
  have := maxLen_run_le p (coinFree_of_noGrow hp) (le_refl (maxLen s))
  rwa [lenBound_eq p hp] at this

/-- A program that never lengthens a word keeps every word at most `maxLen s` long. -/
theorem maxLe_of_noGrow {M : ℕ} : ∀ (p : Prog k), p.NoGrow → ∀ s : Store k, maxLen s ≤ M →
    MaxLe M p s
  | prim _, _, s, hs => hs
  | coin _, h, _, _ => absurd h (by simp [NoGrow, noGrowB])
  | seq p q, h, s, hs => by
    simp only [NoGrow, noGrowB, Bool.and_eq_true] at h
    exact ⟨maxLe_of_noGrow p h.1 s hs,
      maxLe_of_noGrow q h.2 _ ((maxLen_run_noGrow h.1 s).trans hs)⟩
  | ifBlank i p q, h, s, hs => by
    simp only [NoGrow, noGrowB, Bool.and_eq_true] at h
    simp only [MaxLe]
    split_ifs
    · exact maxLe_of_noGrow p h.1 s hs
    · exact maxLe_of_noGrow q h.2 s hs
  | ifBit i p q, h, s, hs => by
    simp only [NoGrow, noGrowB, Bool.and_eq_true] at h
    simp only [MaxLe]
    split_ifs
    · exact maxLe_of_noGrow p h.1 s hs
    · exact maxLe_of_noGrow q h.2 s hs
  | loop i body, h, s, hs => by
    have hb : body.NoGrow := h
    have hiter : ∀ j, maxLen ((roundStep i body)^[j] s) ≤ M := by
      intro j
      induction j with
      | zero => exact hs
      | succ j ih =>
        rw [Function.iterate_succ_apply', roundStep]
        exact (maxLen_run_noGrow hb _).trans ((maxLen_tailAt i _).trans ih)
    exact fun j _ => ⟨hiter j, maxLe_of_noGrow body hb _ ((maxLen_tailAt i _).trans (hiter j))⟩

/-- A tape that a coin-free program leaves alone bounds every intermediate store from below. -/
theorem maxGe_of_preserves {c : Fin k} : ∀ (p : Prog k), p.CoinFree → p.Preserves c →
    ∀ s : Store k, MaxGe (s c).length p s
  | prim _, _, _, s => length_le_maxLen s c
  | coin _, h, _, _ => absurd h (by simp [CoinFree, coinFreeB])
  | seq p q, h, hp, s => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    refine ⟨maxGe_of_preserves p h.1 hp.1 s, ?_⟩
    have := maxGe_of_preserves q h.2 hp.2 (run p s)
    rwa [run_eq_of_preserves p h.1 hp.1] at this
  | ifBlank i p q, h, hp, s => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    simp only [MaxGe]
    split_ifs
    · exact maxGe_of_preserves p h.1 hp.1 s
    · exact maxGe_of_preserves q h.2 hp.2 s
  | ifBit i p q, h, hp, s => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    simp only [MaxGe]
    split_ifs
    · exact maxGe_of_preserves p h.1 hp.1 s
    · exact maxGe_of_preserves q h.2 hp.2 s
  | loop i body, h, hp, s => by
    have hb : body.CoinFree := h
    have hiter : ∀ j, ((roundStep i body)^[j] s) c = s c := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', roundStep, run_eq_of_preserves body hb hp.2, Tape.tailAt,
          Function.update_of_ne (Ne.symm hp.1), ih]
    refine fun j _ => ⟨?_, ?_⟩
    · have := length_le_maxLen ((roundStep i body)^[j] s) c
      rwa [hiter] at this
    · have := maxGe_of_preserves body hb hp.2 (tailAt i ((roundStep i body)^[j] s))
      rwa [Tape.tailAt, Function.update_of_ne (Ne.symm hp.1), hiter] at this

theorem MaxGe.mono {m m' : ℕ} (hm : m' ≤ m) : ∀ {p : Prog k} {s : Store k}, MaxGe m p s →
    MaxGe m' p s
  | prim _, _, h => hm.trans h
  | coin _, _, h => hm.trans h
  | seq _ _, _, h => ⟨h.1.mono hm, h.2.mono hm⟩
  | ifBlank i _ _, s, h => by
    simp only [MaxGe] at h ⊢; split_ifs at h ⊢ <;> exact h.mono hm
  | ifBit i _ _, s, h => by
    simp only [MaxGe] at h ⊢; split_ifs at h ⊢ <;> exact h.mono hm
  | loop _ _, _, h => fun j hj => ⟨hm.trans (h j hj).1, (h j hj).2.mono hm⟩

/-- **A loop whose rounds all cost `R`.** -/
theorem cnt_loop_const (M : ℕ) (i : Fin k) (body : Prog k) (s : Store k) {R : ℕ}
    (hR : ∀ j < (s i).length, cnt M body (tailAt i ((roundStep i body)^[j] s)) = R) :
    cnt M (loop i body) s = 1 + if s i = [] then 1 else (s i).length * (2 * M + 4 + R) := by
  simp only [cnt]
  split_ifs
  · rfl
  · rw [Finset.sum_congr rfl fun j hj => by rw [hR j (Finset.mem_range.mp hj)],
      Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring

theorem cnt_mono {M M' : ℕ} (h : M ≤ M') : ∀ (p : Prog k) (s : Store k), cnt M p s ≤ cnt M' p s
  | prim p, s => by simp only [cnt]; omega
  | coin _, s => by simp only [cnt]; omega
  | seq p q, s => Nat.add_le_add (cnt_mono h p s) (cnt_mono h q _)
  | ifBlank i p q, s => by
    simp only [cnt]; split_ifs
    · exact Nat.add_le_add_left (cnt_mono h p s) 1
    · exact Nat.add_le_add_left (cnt_mono h q s) 1
  | ifBit i p q, s => by
    simp only [cnt]; split_ifs
    · exact Nat.add_le_add_left (cnt_mono h p s) 1
    · exact Nat.add_le_add_left (cnt_mono h q s) 1
  | loop i body, s => by
    simp only [cnt]; split_ifs
    · exact le_rfl
    · refine Nat.add_le_add_left (Finset.sum_le_sum fun j _ => ?_) 1
      have := cnt_mono h body (tailAt i ((roundStep i body)^[j] s))
      omega

end SigabaNeo.ComponentMachines
