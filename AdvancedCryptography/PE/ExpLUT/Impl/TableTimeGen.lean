import PE.ExpLUT.Impl.TableInit

/-!
# Generic time tools for the `TableParse` machine

* `lkB c p`: every write of `p` to tape `c` is a carry, which keeps the length of `c`
  (`len_run_lk`), so the length of `c` bounds every intermediate store from below
  (`maxGe_of_lk`).
* `cnt_forN_le`, `cnt_forN_ge`: the charged time of the counter idiom under an invariant of the
  stores at the rounds.
* `f1L`: `F1` but for the last primitive (`maxLe_of_f1L`).
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTWords SigabaNeo.ComponentMachines.ExpLUTTable

namespace TableTM

variable {k : ℕ}

/-- Every write of the program to tape `c` keeps its length (carries only). -/
def lkB (c : Fin k) : Prog k → Bool
  | .prim (.carry _ _ _) => true
  | .prim p => !p.writes.contains c
  | .coin j => j != c
  | .seq p q => lkB c p && lkB c q
  | .ifBlank _ p q => lkB c p && lkB c q
  | .ifBit _ p q => lkB c p && lkB c q
  | .loop j body => j != c && lkB c body

theorem len_prim_lk {c : Fin k} (p : Prim k) (h : lkB c (.prim p) = true) (s : Tape.Store k) :
    (p.apply s c).length = (s c).length := by
  cases p with
  | carry f i j =>
    simp only [Prim.apply, Function.update_apply]
    split_ifs with hc
    · subst hc; simp
    · rfl
  | _ =>
    rw [Prim.apply_of_not_mem]
    simpa [lkB, Prim.writes] using h

theorem len_run_lk {c : Fin k} : ∀ (p : Prog k), p.CoinFree → lkB c p = true → ∀ s : Tape.Store k,
    (run p s c).length = (s c).length
  | .prim p, _, h, s => by rw [run_prim]; exact len_prim_lk p h s
  | .coin _, hc, _, _ => absurd hc (by simp [CoinFree, coinFreeB])
  | .seq p q, hc, h, s => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    simp only [lkB, Bool.and_eq_true] at h
    rw [run_seq, len_run_lk q hc.2 h.2, len_run_lk p hc.1 h.1]
  | .ifBlank i p q, hc, h, s => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    simp only [lkB, Bool.and_eq_true] at h
    rw [run_ifBlank]; split_ifs
    · exact len_run_lk p hc.1 h.1 s
    · exact len_run_lk q hc.2 h.2 s
  | .ifBit i p q, hc, h, s => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    simp only [lkB, Bool.and_eq_true] at h
    rw [run_ifBit]; split_ifs
    · exact len_run_lk p hc.1 h.1 s
    · exact len_run_lk q hc.2 h.2 s
  | .loop i body, hc, h, s => by
    have hb : body.CoinFree := hc
    simp only [lkB, Bool.and_eq_true, bne_iff_ne] at h
    rw [run_loop]
    generalize (s i).length = n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', len_run_lk body hb h.2, Tape.tailAt,
        Function.update_of_ne (Ne.symm h.1), ih]

theorem roundStep_len_lk {c i : Fin k} (body : Prog k) (hb : body.CoinFree) (hi : i ≠ c)
    (h : lkB c body = true) (s : Tape.Store k) :
    ∀ j, (((roundStep i body)^[j] s) c).length = (s c).length
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', roundStep, len_run_lk body hb h, Tape.tailAt,
      Function.update_of_ne (Ne.symm hi), roundStep_len_lk body hb hi h s j]

/-- A tape whose length a coin-free program keeps bounds every intermediate store from below. -/
theorem maxGe_of_lk {c : Fin k} : ∀ (p : Prog k), p.CoinFree → lkB c p = true →
    ∀ s : Tape.Store k, MaxGe (s c).length p s
  | .prim _, _, _, s => length_le_maxLen s c
  | .coin _, hc, _, _ => absurd hc (by simp [CoinFree, coinFreeB])
  | .seq p q, hc, h, s => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    simp only [lkB, Bool.and_eq_true] at h
    refine ⟨maxGe_of_lk p hc.1 h.1 s, ?_⟩
    have := maxGe_of_lk q hc.2 h.2 (run p s)
    rwa [len_run_lk p hc.1 h.1] at this
  | .ifBlank i p q, hc, h, s => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    simp only [lkB, Bool.and_eq_true] at h
    simp only [MaxGe]; split_ifs
    · exact maxGe_of_lk p hc.1 h.1 s
    · exact maxGe_of_lk q hc.2 h.2 s
  | .ifBit i p q, hc, h, s => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    simp only [lkB, Bool.and_eq_true] at h
    simp only [MaxGe]; split_ifs
    · exact maxGe_of_lk p hc.1 h.1 s
    · exact maxGe_of_lk q hc.2 h.2 s
  | .loop i body, hc, h, s => by
    have hb : body.CoinFree := hc
    simp only [lkB, Bool.and_eq_true, bne_iff_ne] at h
    refine fun j _ => ⟨?_, ?_⟩
    · have := length_le_maxLen ((roundStep i body)^[j] s) c
      rwa [roundStep_len_lk body hb h.1 h.2] at this
    · have := maxGe_of_lk body hb h.2 (tailAt i ((roundStep i body)^[j] s))
      rwa [Tape.tailAt, Function.update_of_ne (Ne.symm h.1), roundStep_len_lk body hb h.1 h.2]
        at this

/-! ### The counter idiom -/

theorem iter_inv (i : Fin k) (body : Prog k) (I : Tape.Store k → Prop)
    (hI : ∀ s, I s → I (run body (tailAt i s))) (s : Tape.Store k) (hs : I s) :
    ∀ j, I ((roundStep i body)^[j] s)
  | 0 => hs
  | j + 1 => by
    rw [Function.iterate_succ_apply', roundStep]; exact hI _ (iter_inv i body I hI s hs j)

theorem cnt_forN_le (M : ℕ) (c t : Fin k) (body : Prog k) (s : Tape.Store k) (I : Tape.Store k → Prop)
    (h0 : I (Function.update s c (s t))) (hI : ∀ s, I s → I (run body (tailAt c s)))
    {R : ℕ} (hR : ∀ s, I s → cnt M body (tailAt c s) ≤ R) :
    cnt M (forN c t body) s ≤ (2 * M + 3) + (2 + (s t).length * (2 * M + 4 + R)) := by
  rw [forN, cnt, run_copy]
  have h := cnt_loop_le M c body (Function.update s c (s t)) (R := R)
    fun j _ => hR _ (iter_inv c body I hI _ h0 j)
  rw [Function.update_self] at h
  have e : cnt M (Prog.prim (Prim.copy c t)) s = 2 * M + 3 := by simp [cnt, Prim.pad]
  rw [e]
  omega

theorem cnt_forN_ge (M : ℕ) (c t : Fin k) (body : Prog k) (s : Tape.Store k) (I : Tape.Store k → Prop)
    (h0 : I (Function.update s c (s t))) (hI : ∀ s, I s → I (run body (tailAt c s)))
    {R : ℕ} (hR : ∀ s, I s → R ≤ cnt M body (tailAt c s)) :
    (s t).length * (2 * M + 4 + R) ≤ cnt M (forN c t body) s := by
  rw [forN, cnt, run_copy]
  have h := cnt_loop_ge' M c body (Function.update s c (s t)) (R := R)
    fun j _ => hR _ (iter_inv c body I hI _ h0 j)
  rw [Function.update_self] at h
  have e : cnt M (Prog.prim (Prim.copy c t)) s = 2 * M + 3 := by simp [cnt, Prim.pad]
  rw [e]
  omega

/-! ### `F1` but for the last primitive -/

/-- `F1`, but the last primitive of a sequence may lengthen a word. -/
def f1L : Prog k → Bool
  | .prim _ => true
  | .seq p q => f1B p && f1L q
  | p => f1B p

theorem maxLe_of_f1L {M : ℕ} (hM : 1 ≤ M) : ∀ (p : Prog k), f1L p = true → ∀ s : Tape.Store k,
    maxLen s ≤ M → MaxLe M p s
  | .prim _, _, _, hs => hs
  | .seq p q, h, s, hs => by
    simp only [f1L, Bool.and_eq_true] at h
    exact ⟨maxLe_of_f1 hM p h.1 s hs, maxLe_of_f1L hM q h.2 _ (maxLen_run_f1 hM p h.1 s hs)⟩
  | .coin _, h, s, hs => maxLe_of_f1 hM _ h s hs
  | .ifBlank _ _ _, h, s, hs => maxLe_of_f1 hM _ h s hs
  | .ifBit _ _ _, h, s, hs => maxLe_of_f1 hM _ h s hs
  | .loop _ _, h, s, hs => maxLe_of_f1 hM _ h s hs

end TableTM

end AdvancedCryptography.ExpLUT.Arch
