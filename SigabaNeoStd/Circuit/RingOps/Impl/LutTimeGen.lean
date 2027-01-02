import SigabaNeoStd.Machines.ComponentMachine.Time
import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.MatLoops

/-!
# Generic timing tools for `LutCoefs`

* `CostF P s0 M p R`: on every store that agrees with `s0` on the tapes `P`, `cnt M p` is `R`.
  Sequences, loops over a copy of a word of `P` (`cloop`), `loadG` and `swapG` compose (the
  tapes of `P` must be preserved by the parts).
* `maxLen_run_le_cnt0`, `maxLe_grow`, `cnt_le_mul`: every primitive lengthens the longest word by
  at most one cell, so `exactTime p s ≤ (maxLen s + cnt 0 p s + 1) · cnt 0 p s`
  (`exactTime_le_grow`).
-/

namespace SigabaNeo.Circuit.RingOps.LutTM

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic SigabaNeo.ComponentMachines.RingArithmetic.MatLoops

variable {k : ℕ}

theorem cnt_seq (M : ℕ) (p q : Prog k) (s : Tape.Store k) :
    cnt M (.seq p q) s = cnt M p s + cnt M q (run p s) := rfl

/-! ### Costs on stores with fixed tapes -/

/-- The store agrees with `s0` on the tapes `P`. -/
def Fix (P : Finset (Fin k)) (s0 t : Tape.Store k) : Prop := ∀ i ∈ P, t i = s0 i

/-- On every store agreeing with `s0` on `P`, `cnt M p` is `R`. -/
def CostF (P : Finset (Fin k)) (s0 : Tape.Store k) (M : ℕ) (p : Prog k) (R : ℕ) : Prop :=
  ∀ t, Fix P s0 t → cnt M p t = R

theorem fix_run {P : Finset (Fin k)} {s0 t : Tape.Store k} {p : Prog k} (hc : p.CoinFree)
    (hP : ∀ i ∈ P, p.preservesB i = true) (h : Fix P s0 t) : Fix P s0 (run p t) := fun i hi =>
  (run_eq_of_preserves p hc (preserves_of_preservesB (hP i hi)) t).trans (h i hi)

theorem costF_of {P : Finset (Fin k)} {s0 : Tape.Store k} {M : ℕ} {p : Prog k} {R : ℕ}
    (h : ∀ t, cnt M p t = R) : CostF P s0 M p R := fun t _ => h t

theorem costF_congr {P : Finset (Fin k)} {s0 : Tape.Store k} {M : ℕ} {p : Prog k} {R R' : ℕ}
    (h : CostF P s0 M p R) (e : R = R') : CostF P s0 M p R' := e ▸ h

theorem costF_seq {P : Finset (Fin k)} {s0 : Tape.Store k} {M : ℕ} {p q : Prog k} {a b : ℕ}
    (hc : p.CoinFree) (hP : ∀ i ∈ P, p.preservesB i = true) (hp : CostF P s0 M p a)
    (hq : CostF P s0 M q b) : CostF P s0 M (.seq p q) (a + b) := fun t ht => by
  rw [cnt_seq, hp t ht, hq _ (fix_run hc hP ht)]

theorem costF_cloop {P : Finset (Fin k)} {s0 : Tape.Store k} {M : ℕ} {C W : Fin k}
    {body : Prog k} {R : ℕ} (hc : body.CoinFree) (hP : ∀ i ∈ P, body.preservesB i = true)
    (hC : C ∉ P) (hW : W ∈ P) (hb : CostF P s0 M body R) :
    CostF P s0 M (cloop C W body) (cLp M (s0 W).length R) := fun t ht => by
  rw [cnt_cloop_pres M C W body hc (· ∈ P) (fun i hi => preserves_of_preservesB (hP i hi)) hC R
    s0 hb t ht, ht W hW]

theorem costF_loadG {P : Finset (Fin k)} {s0 : Tape.Store k} {M : ℕ} {C W S x : Fin k}
    (hW : W ∈ P) : CostF P s0 M (loadG C W S x) (cLp M (s0 W).length (4 * M + 8)) :=
  fun t ht => by rw [cnt_loadG', ht W hW]

theorem costF_swapG {P : Finset (Fin k)} {s0 : Tape.Store k} {M : ℕ} {C W q a f : Fin k}
    (hW : W ∈ P) : CostF P s0 M (swapG C W q a f) (cLp M (s0 W).length (10 * M + 17)) :=
  fun t ht => by rw [cnt_swapG', ht W hW]

theorem cLp_le (M w R : ℕ) : cLp M w R ≤ 2 * M + 5 + w * (2 * M + 4 + R) := by
  unfold cLp; split_ifs <;> omega

theorem cLp_ge (M w R : ℕ) : w * (2 * M + 4 + R) ≤ cLp M w R := by
  unfold cLp; split_ifs with h
  · subst h; simp
  · omega

/-! ### Growth -/

theorem iter_maxLen_le (i : Fin k) (body : Prog k) (s : Tape.Store k)
    (hb : ∀ t, maxLen (run body t) ≤ maxLen t + cnt 0 body t) (j : ℕ) :
    maxLen ((roundStep i body)^[j] s) ≤ maxLen s +
      ∑ l ∈ Finset.range j, cnt 0 body (tailAt i ((roundStep i body)^[l] s)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Finset.sum_range_succ]
    have := hb (tailAt i ((roundStep i body)^[j] s))
    have h2 := maxLen_tailAt i ((roundStep i body)^[j] s)
    simp only [roundStep] at this ⊢
    omega

theorem maxLen_run_le_cnt0 : ∀ (p : Prog k) (s : Tape.Store k),
    maxLen (run p s) ≤ maxLen s + cnt 0 p s
  | .prim p, s => by
    have := Prim.maxLen_apply p s (le_refl (maxLen s))
    have hg : p.grow ≤ 1 := by cases p <;> simp [Prim.grow]
    simp only [run, cnt]; omega
  | .coin i, s => by
    simp only [run, cnt]
    exact maxLen_update_le s i _ (by omega) (by simp)
  | .seq p q, s => by
    have h1 := maxLen_run_le_cnt0 p s
    have h2 := maxLen_run_le_cnt0 q (run p s)
    simp only [run, cnt]; omega
  | .ifBlank i p q, s => by
    have h1 := maxLen_run_le_cnt0 p s
    have h2 := maxLen_run_le_cnt0 q s
    simp only [run, cnt]; split_ifs <;> omega
  | .ifBit i p q, s => by
    have h1 := maxLen_run_le_cnt0 p s
    have h2 := maxLen_run_le_cnt0 q s
    simp only [run, cnt]; split_ifs <;> omega
  | .loop i body, s => by
    have key : ∀ j, maxLen ((roundStep i body)^[j] s) ≤ maxLen s +
        ∑ l ∈ Finset.range j, cnt 0 body (tailAt i ((roundStep i body)^[l] s)) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply', Finset.sum_range_succ]
        have := maxLen_run_le_cnt0 body (tailAt i ((roundStep i body)^[j] s))
        have h2 := maxLen_tailAt i ((roundStep i body)^[j] s)
        simp only [roundStep] at this ⊢
        omega
    have e : run (.loop i body) s = (roundStep i body)^[(s i).length] s := rfl
    rw [e]
    refine (key _).trans ?_
    simp only [cnt]
    split_ifs with h
    · simp [h]
    · have : ∑ l ∈ Finset.range (s i).length, cnt 0 body (tailAt i ((roundStep i body)^[l] s)) ≤
          ∑ l ∈ Finset.range (s i).length,
            ((2 * 0 + 3 + cnt 0 body (tailAt i ((roundStep i body)^[l] s))) + 1) :=
        Finset.sum_le_sum fun _ _ => by omega
      omega

theorem maxLe_mono' {M M' : ℕ} (hM : M ≤ M') : ∀ {p : Prog k} {s : Tape.Store k}, MaxLe M p s →
    MaxLe M' p s
  | .prim _, _, h => le_trans h hM
  | .coin _, _, h => le_trans h hM
  | .seq _ _, _, h => ⟨maxLe_mono' hM h.1, maxLe_mono' hM h.2⟩
  | .ifBlank _ _ _, s, h => by
    simp only [MaxLe] at h ⊢; split_ifs at h ⊢ <;> exact maxLe_mono' hM h
  | .ifBit _ _ _, s, h => by
    simp only [MaxLe] at h ⊢; split_ifs at h ⊢ <;> exact maxLe_mono' hM h
  | .loop _ _, _, h => fun j hj => ⟨(h j hj).1.trans hM, maxLe_mono' hM (h j hj).2⟩

theorem maxLe_grow : ∀ (p : Prog k) (s : Tape.Store k), MaxLe (maxLen s + cnt 0 p s) p s
  | .prim _, s => by simp only [MaxLe]; omega
  | .coin _, s => by simp only [MaxLe]; omega
  | .seq p q, s => by
    refine ⟨maxLe_mono' ?_ (maxLe_grow p s), maxLe_mono' ?_ (maxLe_grow q (run p s))⟩
    · simp only [cnt]; omega
    · have := maxLen_run_le_cnt0 p s
      simp only [cnt]; omega
  | .ifBlank i p q, s => by
    simp only [MaxLe]
    split_ifs with h
    · exact maxLe_mono' (by simp only [cnt, if_pos h]; omega) (maxLe_grow p s)
    · exact maxLe_mono' (by simp only [cnt, if_neg h]; omega) (maxLe_grow q s)
  | .ifBit i p q, s => by
    simp only [MaxLe]
    split_ifs with h
    · exact maxLe_mono' (by simp only [cnt, if_pos h]; omega) (maxLe_grow p s)
    · exact maxLe_mono' (by simp only [cnt, if_neg h]; omega) (maxLe_grow q s)
  | .loop i body, s => by
    intro j hj
    have hne : s i ≠ [] := fun h => by simp [h] at hj
    have hc : cnt 0 (.loop i body) s = 1 + ∑ l ∈ Finset.range (s i).length,
        ((2 * 0 + 3 + cnt 0 body (tailAt i ((roundStep i body)^[l] s))) + 1) := by
      simp only [cnt, if_neg hne]
    have hsplit : ∑ l ∈ Finset.range (j + 1), cnt 0 body (tailAt i ((roundStep i body)^[l] s)) ≤
        ∑ l ∈ Finset.range (s i).length,
          ((2 * 0 + 3 + cnt 0 body (tailAt i ((roundStep i body)^[l] s))) + 1) :=
      by
        have hsub : Finset.range (j + 1) ⊆ Finset.range (s i).length := by
          intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
        refine (Finset.sum_le_sum_of_subset hsub).trans (Finset.sum_le_sum fun l _ => ?_)
        omega
    rw [Finset.sum_range_succ] at hsplit
    have hk := iter_maxLen_le i body s (maxLen_run_le_cnt0 body) j
    have hb := maxLe_grow body (tailAt i ((roundStep i body)^[j] s))
    have h2 := maxLen_tailAt i ((roundStep i body)^[j] s)
    refine ⟨by omega, maxLe_mono' ?_ hb⟩
    omega

theorem cnt_le_mul (M : ℕ) : ∀ (p : Prog k) (s : Tape.Store k), cnt M p s ≤ (M + 1) * cnt 0 p s
  | .prim p, s => by simp only [cnt]; nlinarith
  | .coin _, s => by simp only [cnt]; nlinarith
  | .seq p q, s => by
    have h1 := cnt_le_mul M p s
    have h2 := cnt_le_mul M q (run p s)
    simp only [cnt]; nlinarith
  | .ifBlank i p q, s => by
    have h1 := cnt_le_mul M p s
    have h2 := cnt_le_mul M q s
    simp only [cnt]; split_ifs <;> nlinarith
  | .ifBit i p q, s => by
    have h1 := cnt_le_mul M p s
    have h2 := cnt_le_mul M q s
    simp only [cnt]; split_ifs <;> nlinarith
  | .loop i body, s => by
    simp only [cnt]
    split_ifs
    · nlinarith
    · have : ∑ j ∈ Finset.range (s i).length,
          ((2 * M + 3 + cnt M body (tailAt i ((roundStep i body)^[j] s))) + 1) ≤
          ∑ j ∈ Finset.range (s i).length,
          (M + 1) * ((2 * 0 + 3 + cnt 0 body (tailAt i ((roundStep i body)^[j] s))) + 1) :=
        Finset.sum_le_sum fun j _ => by
          have := cnt_le_mul M body (tailAt i ((roundStep i body)^[j] s)); nlinarith
      rw [← Finset.mul_sum] at this
      nlinarith

theorem exactTime_le_grow (p : Prog k) (s : Tape.Store k) :
    exactTime p s ≤ (maxLen s + cnt 0 p s + 1) * cnt 0 p s :=
  (exactTime_le_cnt p s (maxLe_grow p s)).trans (cnt_le_mul _ p s)

end SigabaNeo.Circuit.RingOps.LutTM
