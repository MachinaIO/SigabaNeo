import SigabaNeoStd.Machines.ComponentMachine.Automorphism.Blocks
import SigabaNeoStd.Machines.Prog.Macros
import SigabaNeoStd.Machines.Prog.ExactBounds
import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.Rep

/-!
# Charged steps of loops and of loop-free programs

* `cnt_le_loopFree`: a loop-free program costs at most `pcount · (2 M + 5)` on any store.
* `cnt_loop_le`, `cnt_cloop_le`, `le_cnt_loop`, `le_cnt_cloop`: loops whose rounds cost at most
  (at least) `R` on every store.
* `maxLe_lenBound`: the length bound `lenBound p L` bounds every intermediate store of `p`.
* `size_eq_clog`: `Nat.size n = ⌈log₂ (n + 1)⌉`.
-/

namespace SigabaNeo.ComponentMachines.Automorphism

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic

variable {k : ℕ}

theorem cnt_le_loopFree (M : ℕ) : ∀ (p : Prog k), p.LoopFree → ∀ s : Store k,
    cnt M p s ≤ pcount p * (2 * M + 5)
  | .prim q, _, s => by cases q <;> (simp only [cnt, pcount, Prim.pad]; omega)
  | .coin _, _, s => by simp only [cnt, pcount]; omega
  | .seq p q, h, s => by
    have h1 := cnt_le_loopFree M p h.1 s
    have h2 := cnt_le_loopFree M q h.2 (run p s)
    simp only [cnt, pcount, Nat.add_mul]; omega
  | .ifBlank i p q, h, s => by
    have h1 := cnt_le_loopFree M p h.1 s
    have h2 := cnt_le_loopFree M q h.2 s
    simp only [cnt, pcount, Nat.add_mul]; split_ifs <;> omega
  | .ifBit i p q, h, s => by
    have h1 := cnt_le_loopFree M p h.1 s
    have h2 := cnt_le_loopFree M q h.2 s
    simp only [cnt, pcount, Nat.add_mul]; split_ifs <;> omega
  | .loop _ _, h, _ => h.elim

theorem cnt_loop_le (M : ℕ) (i : Fin k) (body : Prog k) (R : ℕ)
    (hR : ∀ t : Store k, cnt M body t ≤ R) (s : Store k) :
    cnt M (.loop i body) s ≤ 2 + (s i).length * (2 * M + 4 + R) := by
  simp only [cnt]
  split_ifs
  · omega
  · have := Finset.sum_le_sum (s := Finset.range (s i).length)
      (f := fun j => 2 * M + 3 + cnt M body (tailAt i ((roundStep i body)^[j] s)) + 1)
      (g := fun _ => 2 * M + 4 + R) fun j _ => by
        have := hR (tailAt i ((roundStep i body)^[j] s)); omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    omega

theorem le_cnt_loop (M : ℕ) (i : Fin k) (body : Prog k) (R : ℕ)
    (hR : ∀ t : Store k, R ≤ cnt M body t) (s : Store k) :
    (s i).length * (2 * M + 4 + R) ≤ cnt M (.loop i body) s := by
  simp only [cnt]
  split_ifs with h
  · simp [h]
  · have := Finset.sum_le_sum (s := Finset.range (s i).length)
      (g := fun j => 2 * M + 3 + cnt M body (tailAt i ((roundStep i body)^[j] s)) + 1)
      (f := fun _ => 2 * M + 4 + R) fun j _ => by
        have := hR (tailAt i ((roundStep i body)^[j] s)); omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    omega

theorem cnt_cloop_le (M : ℕ) (C W : Fin k) (body : Prog k) (R : ℕ)
    (hR : ∀ t : Store k, cnt M body t ≤ R) (s : Store k) :
    cnt M (cloop C W body) s ≤ 2 * M + 5 + (s W).length * (2 * M + 4 + R) := by
  have h := cnt_loop_le M C body R hR (run (.prim (.copy C W)) s)
  simp only [run_copy, Function.update_self] at h
  show 2 * (M + Prim.pad (.copy C W)) + 3 + cnt M (.loop C body) (run (.prim (.copy C W)) s) ≤ _
  simp only [Prim.pad, run_copy]
  omega

theorem le_cnt_cloop (M : ℕ) (C W : Fin k) (body : Prog k) (R : ℕ)
    (hR : ∀ t : Store k, R ≤ cnt M body t) (s : Store k) :
    (s W).length * (2 * M + 4 + R) ≤ cnt M (cloop C W body) s := by
  have h := le_cnt_loop M C body R hR (run (.prim (.copy C W)) s)
  simp only [run_copy, Function.update_self] at h
  show _ ≤ 2 * (M + Prim.pad (.copy C W)) + 3 + cnt M (.loop C body) (run (.prim (.copy C W)) s)
  simp only [Prim.pad, run_copy]
  omega

/-! ### Length bounds of intermediate stores -/

theorem le_lenBound : ∀ (p : Prog k) (L : ℕ), L ≤ lenBound p L
  | .prim _, L => by simp [lenBound]
  | .coin _, L => by simp [lenBound]
  | .seq p q, L => (le_lenBound p L).trans (le_lenBound q _)
  | .ifBlank _ p q, L => (le_lenBound p L).trans (le_max_left _ _)
  | .ifBit _ p q, L => (le_lenBound p L).trans (le_max_left _ _)
  | .loop _ body, L => le_iterMax (lenBound body) (j := 0) (Nat.zero_le L)

/-- **The length bound bounds every intermediate store.** -/
theorem maxLe_lenBound : ∀ (p : Prog k), p.CoinFree → ∀ (L : ℕ) (s : Store k), maxLen s ≤ L →
    MaxLe (lenBound p L) p s
  | .prim _, _, L, s, hs => le_trans hs (le_lenBound _ L)
  | .coin _, hc, _, _, _ => absurd hc (by simp [CoinFree, coinFreeB])
  | .seq p q, hc, L, s, hs => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    exact ⟨maxLe_mono' (le_lenBound q _) (maxLe_lenBound p hc.1 L s hs),
      maxLe_lenBound q hc.2 _ _ (maxLen_run_le p hc.1 hs)⟩
  | .ifBlank i p q, hc, L, s, hs => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    simp only [MaxLe, lenBound]
    split_ifs
    · exact maxLe_mono' (le_max_left _ _) (maxLe_lenBound p hc.1 L s hs)
    · exact maxLe_mono' (le_max_right _ _) (maxLe_lenBound q hc.2 L s hs)
  | .ifBit i p q, hc, L, s, hs => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    simp only [MaxLe, lenBound]
    split_ifs
    · exact maxLe_mono' (le_max_left _ _) (maxLe_lenBound p hc.1 L s hs)
    · exact maxLe_mono' (le_max_right _ _) (maxLe_lenBound q hc.2 L s hs)
  | .loop i body, hc, L, s, hs => by
    simp only [CoinFree, coinFreeB] at hc
    intro j hj
    have hiL : (s i).length ≤ L := (length_le_maxLen s i).trans hs
    have hj' := maxLen_roundStep_iter i body hc hs j
    refine ⟨hj'.trans (le_iterMax _ (by omega)), ?_⟩
    have ht : maxLen (tailAt i ((roundStep i body)^[j] s)) ≤ (lenBound body)^[j] L := by
      refine le_trans ?_ hj'
      refine (maxLen_le_iff _ _).mpr fun t => ?_
      refine le_trans ?_ (length_le_maxLen _ t)
      simp only [tailAt, Function.update_apply]
      split_ifs with h
      · subst h; simp
      · exact le_rfl
    have := maxLe_lenBound body hc _ _ ht
    refine maxLe_mono' ?_ this
    rw [← Function.iterate_succ_apply' (lenBound body)]
    exact le_iterMax _ (by omega)

/-- The steps of a loop-free coin-free program. -/
theorem exactTime_le_loopFree (p : Prog k) (hp : p.LoopFree) (hc : p.CoinFree) {L : ℕ}
    {s : Store k} (hs : maxLen s ≤ L) : exactTime p s ≤ pcount p * (2 * (L + pcount p) + 5) :=
  (exactTime_le_timeBound p hc L s hs).trans (timeBound_le_pcount p hp L)

/-! ### Sizes -/

theorem size_eq_clog (n : ℕ) : Nat.size n = Nat.clog 2 (n + 1) := by
  have key : ∀ m, Nat.size n ≤ m ↔ Nat.clog 2 (n + 1) ≤ m := fun m => by
    rw [Nat.size_le, Nat.clog_le_iff_le_pow (by norm_num)]
    omega
  exact le_antisymm ((key _).mpr le_rfl) ((key _).mp le_rfl)

end SigabaNeo.ComponentMachines.Automorphism
