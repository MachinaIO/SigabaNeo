import SigabaNeoStd.Machines.IRMachine.Basic
import SigabaNeoStd.Machines.IRMachine.Unary

/-!
# Length and time bounds for word machines

Generic bounds (adapted from the word-port machines of the Regev example):

* `F1`: programs without coins whose primitives never lengthen a word, except `eq`, which writes a
  one-bit word. On words at most `M ≥ 1` long they keep every word at most `M` long
  (`maxLe_of_f1`).
* `cnt_loop_le`, `cntU`, `cnt_le_cntU`: upper bounds on the charged time `cnt` of loops and of
  loop-free programs.
* `cnt_loop_ge`: a lower bound on the charged time of a loop.
* `exactTime_unaryB_le`: the time of `unaryB`.
-/

namespace SigabaNeo.IRMachines.ExpLUTWords

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.IRMachines

variable {k : ℕ}

/-! ### Programs that lengthen no word but by `eq` -/

/-- The primitives that write no word longer than the longest one, or a one-bit word. -/
def f1PrimB : Prim k → Bool
  | .eq _ _ _ => true
  | p => p.noGrowB

/-- No coin, and only `f1PrimB` primitives. -/
def f1B : Prog k → Bool
  | prim p => f1PrimB p
  | coin _ => false
  | seq p q => f1B p && f1B q
  | ifBlank _ p q => f1B p && f1B q
  | ifBit _ p q => f1B p && f1B q
  | loop _ body => f1B body

/-- `F1 p`: `p` has no coin and lengthens no word beyond one bit but by its own words. -/
def F1 (p : Prog k) : Prop := f1B p = true

instance (p : Prog k) : Decidable (F1 p) := inferInstanceAs (Decidable (_ = _))

theorem coinFree_of_f1 : ∀ {p : Prog k}, F1 p → p.CoinFree
  | prim _, _ => rfl
  | coin _, h => absurd h (by simp [F1, f1B])
  | seq p q, h => by
    simp only [F1, f1B, Bool.and_eq_true] at h
    exact (Bool.and_eq_true _ _).mpr ⟨coinFree_of_f1 h.1, coinFree_of_f1 h.2⟩
  | ifBlank _ p q, h => by
    simp only [F1, f1B, Bool.and_eq_true] at h
    exact (Bool.and_eq_true _ _).mpr ⟨coinFree_of_f1 h.1, coinFree_of_f1 h.2⟩
  | ifBit _ p q, h => by
    simp only [F1, f1B, Bool.and_eq_true] at h
    exact (Bool.and_eq_true _ _).mpr ⟨coinFree_of_f1 h.1, coinFree_of_f1 h.2⟩
  | loop _ body, h => coinFree_of_f1 (p := body) h

theorem maxLen_apply_f1 {p : Prim k} (hp : f1PrimB p = true) {M : ℕ} (hM : 1 ≤ M) {s : Tape.Store k}
    (hs : maxLen s ≤ M) : maxLen (p.apply s) ≤ M := by
  by_cases he : ∃ i j f, p = .eq i j f
  · obtain ⟨i, j, f, rfl⟩ := he
    exact maxLen_update_le s f _ hs (by simpa using hM)
  · have hng : p.noGrowB = true := by
      cases p <;> simp_all [f1PrimB]
    have h := Prim.maxLen_apply p s hs
    rwa [Prim.grow_of_noGrowB hng, Nat.add_zero] at h

theorem maxLen_run_f1 {M : ℕ} (hM : 1 ≤ M) : ∀ (p : Prog k), F1 p → ∀ s : Tape.Store k,
    maxLen s ≤ M → maxLen (run p s) ≤ M
  | prim p, h, s, hs => maxLen_apply_f1 h hM hs
  | coin _, h, _, _ => absurd h (by simp [F1, f1B])
  | seq p q, h, s, hs => by
    simp only [F1, f1B, Bool.and_eq_true] at h
    exact maxLen_run_f1 hM q h.2 _ (maxLen_run_f1 hM p h.1 s hs)
  | ifBlank i p q, h, s, hs => by
    simp only [F1, f1B, Bool.and_eq_true] at h
    rw [run_ifBlank]; split_ifs
    · exact maxLen_run_f1 hM p h.1 s hs
    · exact maxLen_run_f1 hM q h.2 s hs
  | ifBit i p q, h, s, hs => by
    simp only [F1, f1B, Bool.and_eq_true] at h
    rw [run_ifBit]; split_ifs
    · exact maxLen_run_f1 hM p h.1 s hs
    · exact maxLen_run_f1 hM q h.2 s hs
  | loop i body, h, s, hs => by
    have hb : F1 body := h
    rw [run_loop]
    generalize (s i).length = n
    induction n with
    | zero => exact hs
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact maxLen_run_f1 hM body hb _ ((maxLen_tailAt i _).trans ih)

/-- An `F1` program keeps every word at most `M ≥ 1` long. -/
theorem maxLe_of_f1 {M : ℕ} (hM : 1 ≤ M) : ∀ (p : Prog k), F1 p → ∀ s : Tape.Store k,
    maxLen s ≤ M → MaxLe M p s
  | prim _, _, s, hs => hs
  | coin _, h, _, _ => absurd h (by simp [F1, f1B])
  | seq p q, h, s, hs => by
    simp only [F1, f1B, Bool.and_eq_true] at h
    exact ⟨maxLe_of_f1 hM p h.1 s hs, maxLe_of_f1 hM q h.2 _ (maxLen_run_f1 hM p h.1 s hs)⟩
  | ifBlank i p q, h, s, hs => by
    simp only [F1, f1B, Bool.and_eq_true] at h
    simp only [MaxLe]; split_ifs
    · exact maxLe_of_f1 hM p h.1 s hs
    · exact maxLe_of_f1 hM q h.2 s hs
  | ifBit i p q, h, s, hs => by
    simp only [F1, f1B, Bool.and_eq_true] at h
    simp only [MaxLe]; split_ifs
    · exact maxLe_of_f1 hM p h.1 s hs
    · exact maxLe_of_f1 hM q h.2 s hs
  | loop i body, h, s, hs => by
    have hb : F1 body := h
    have hiter : ∀ j, maxLen ((roundStep i body)^[j] s) ≤ M := by
      intro j
      induction j with
      | zero => exact hs
      | succ j ih =>
        rw [Function.iterate_succ_apply', roundStep]
        exact maxLen_run_f1 hM body hb _ ((maxLen_tailAt i _).trans ih)
    exact fun j _ => ⟨hiter j, maxLe_of_f1 hM body hb _ ((maxLen_tailAt i _).trans (hiter j))⟩

/-! ### Charged time -/

/-- A loop whose rounds are charged at most `R`. -/
theorem cnt_loop_le (M : ℕ) (i : Fin k) (body : Prog k) (s : Tape.Store k) {R : ℕ}
    (hR : ∀ j < (s i).length, cnt M body (tailAt i ((roundStep i body)^[j] s)) ≤ R) :
    cnt M (loop i body) s ≤ 2 + (s i).length * (2 * M + 4 + R) := by
  simp only [cnt]
  split_ifs
  · omega
  · have : ∑ j ∈ Finset.range (s i).length,
        ((2 * M + 3 + cnt M body (tailAt i ((roundStep i body)^[j] s))) + 1) ≤
        ∑ _j ∈ Finset.range (s i).length, (2 * M + 4 + R) :=
      Finset.sum_le_sum fun j hj => by have := hR j (Finset.mem_range.mp hj); omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    omega

/-- A bound on the charged time of a program without loops (`0` for a loop). -/
def cntU (M : ℕ) : Prog k → ℕ
  | prim p => 2 * (M + p.pad) + 3
  | coin _ => 2 * M + 4
  | seq p q => cntU M p + cntU M q
  | ifBlank _ p q => 1 + max (cntU M p) (cntU M q)
  | ifBit _ p q => 1 + max (cntU M p) (cntU M q)
  | loop _ _ => 0

/-- `p` has no loop. -/
def loopFreeB : Prog k → Bool
  | prim _ | coin _ => true
  | seq p q | ifBlank _ p q | ifBit _ p q => loopFreeB p && loopFreeB q
  | loop _ _ => false

theorem cnt_le_cntU (M : ℕ) : ∀ (p : Prog k), loopFreeB p = true → ∀ s : Tape.Store k,
    cnt M p s ≤ cntU M p
  | prim _, _, _ => le_rfl
  | coin _, _, _ => le_rfl
  | seq p q, h, s => by
    simp only [loopFreeB, Bool.and_eq_true] at h
    exact Nat.add_le_add (cnt_le_cntU M p h.1 s) (cnt_le_cntU M q h.2 _)
  | ifBlank i p q, h, s => by
    simp only [loopFreeB, Bool.and_eq_true] at h
    simp only [cnt, cntU]; split_ifs
    · have := cnt_le_cntU M p h.1 s; omega
    · have := cnt_le_cntU M q h.2 s; omega
  | ifBit i p q, h, s => by
    simp only [loopFreeB, Bool.and_eq_true] at h
    simp only [cnt, cntU]; split_ifs
    · have := cnt_le_cntU M p h.1 s; omega
    · have := cnt_le_cntU M q h.2 s; omega
  | loop _ _, h, _ => absurd h (by simp [loopFreeB])


/-- A loop is charged at least `2 M + 4` per round. -/
theorem cnt_loop_ge (M : ℕ) (i : Fin k) (body : Prog k) (s : Store k) :
    (s i).length * (2 * M + 4) ≤ cnt M (loop i body) s := by
  simp only [cnt]
  split_ifs with h
  · simp [h]
  · have : ∑ _j ∈ Finset.range (s i).length, (2 * M + 4) ≤
        ∑ j ∈ Finset.range (s i).length,
          ((2 * M + 3 + cnt M body (tailAt i ((roundStep i body)^[j] s))) + 1) :=
      Finset.sum_le_sum fun j _ => by omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    omega

/-- The time of a unary conversion, charged at `M`. -/
theorem exactTime_unaryB_le {src rem cnt' dst tmp : Fin k} (h1 : src ≠ rem) (h2 : src ≠ cnt')
    (h3 : src ≠ dst) (h4 : src ≠ tmp) (h5 : rem ≠ cnt') (h6 : rem ≠ dst) (h7 : rem ≠ tmp)
    (h8 : cnt' ≠ dst) (h9 : cnt' ≠ tmp) (h10 : dst ≠ tmp)
    (s : Store k) (hrem : s rem = []) (hcnt : s cnt' = []) (hdst : s dst = []) (htmp : s tmp = [])
    {M : ℕ} (hM : maxLen s ≤ M) (hv : bitsVal (s src) ≤ M) :
    exactTime (unaryB src rem cnt' dst tmp) s ≤ 20 * ((s src).length + bitsVal (s src) + 1) * (M + 1) :=
  (exactTime_le_cnt _ s (maxLe_unaryB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 s
    hrem hcnt hdst htmp hM hv)).trans
    (cnt_unaryB_le h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 s hrem hcnt hdst htmp M)

end SigabaNeo.IRMachines.ExpLUTWords
