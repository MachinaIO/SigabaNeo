import PE.ExpLUT.Impl.TablePre

/-!
# The time of the prelude of the `TableParse` machine

Upper bounds through charged times: `TB M p s R` says that every intermediate store of `p` on `s`
has words at most `M` long and that the charged time is at most `R`, so `exactTime p s ≤ R`.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTWords SigabaNeo.ComponentMachines.ExpLUTTable
open scoped Prog
open AdvancedCryptography.PE.BranchingProgram

namespace TableTM

section
variable {k : ℕ}

/-- Words at most `M` long and a charged time at most `R`. -/
def TB (M : ℕ) (p : Prog k) (s : Tape.Store k) (R : ℕ) : Prop :=
  MaxLe M p s ∧ ComponentMachines.cnt M p s ≤ R

theorem TB.time {M : ℕ} {p : Prog k} {s : Tape.Store k} {R : ℕ} (h : TB M p s R) :
    exactTime p s ≤ R := (exactTime_le_cnt p s h.1).trans h.2

theorem TB.mono {M : ℕ} {p : Prog k} {s : Tape.Store k} {R R' : ℕ} (h : TB M p s R)
    (hR : R ≤ R') : TB M p s R' := ⟨h.1, h.2.trans hR⟩

theorem TB.seq {M : ℕ} {p q : Prog k} {s : Tape.Store k} {R1 R2 : ℕ} (h1 : TB M p s R1)
    (h2 : TB M q (run p s) R2) : TB M (p ⨾ q) s (R1 + R2) :=
  ⟨⟨h1.1, h2.1⟩, Nat.add_le_add h1.2 h2.2⟩

theorem TB.prim {M : ℕ} (p : Prim k) {s : Tape.Store k} (h : maxLen s ≤ M) :
    TB M (Prog.prim p) s (2 * M + 5) :=
  ⟨h, by simp only [ComponentMachines.cnt]; have : p.pad ≤ 1 := by cases p <;> simp [Prim.pad]
         omega⟩

theorem TB.assoc {M : ℕ} {p q r : Prog k} {s : Tape.Store k} {R : ℕ}
    (h : TB M ((p ⨾ q) ⨾ r) s R) : TB M (p ⨾ (q ⨾ r)) s R := by
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hc⟩ := h
  refine ⟨⟨h1, h2, h3⟩, ?_⟩
  simp only [ComponentMachines.cnt, run_seq] at hc ⊢
  omega

theorem TB.noGrow {M : ℕ} {p : Prog k} (hp : p.NoGrow) (hl : loopFreeB p = true)
    {s : Tape.Store k} (h : maxLen s ≤ M) : TB M p s (cntU M p) :=
  ⟨maxLe_of_noGrow p hp s h, cnt_le_cntU M p hl s⟩

theorem roundStep_iter_G {σ : Type} (i : Fin k) (body : Prog k) (G : σ → Tape.Store k)
    (step : σ → σ)
    (hstep : ∀ a w, run body (Function.update (G a) i w) = Function.update (G (step a)) i w) :
    ∀ j a w, (roundStep i body)^[j] (Function.update (G a) i w) =
      Function.update (G (step^[j] a)) i (w.drop j)
  | 0, a, w => rfl
  | j + 1, a, w => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have e : roundStep i body (Function.update (G a) i w) = Function.update (G (step a)) i w.tail := by
      rw [roundStep, tailAt, Function.update_self, Function.update_idem, hstep]
    rw [e, roundStep_iter_G i body G step hstep j, List.drop_tail]

/-- A loop on stores `G a` with the counter aside. -/
theorem TB.loopG {σ : Type} {M : ℕ} (i : Fin k) (body : Prog k) (G : σ → Tape.Store k)
    (step : σ → σ)
    (hstep : ∀ a w, run body (Function.update (G a) i w) = Function.update (G (step a)) i w)
    (a : σ) (w : List Bool) {R : ℕ}
    (hM : ∀ j < w.length, maxLen (Function.update (G (step^[j] a)) i (w.drop j)) ≤ M)
    (hR : ∀ j < w.length, TB M body (Function.update (G (step^[j] a)) i (w.drop (j + 1))) R) :
    TB M (loop i body) (Function.update (G a) i w) (2 + w.length * (2 * M + 4 + R)) := by
  have ht : ∀ j, tailAt i ((roundStep i body)^[j] (Function.update (G a) i w)) =
      Function.update (G (step^[j] a)) i (w.drop (j + 1)) := fun j => by
    rw [roundStep_iter_G i body G step hstep, tailAt, Function.update_self, Function.update_idem,
      List.tail_drop]
  refine ⟨fun j hj => ?_, ?_⟩
  · simp only [Function.update_self] at hj
    rw [ht, roundStep_iter_G i body G step hstep]
    exact ⟨hM j hj, (hR j hj).1⟩
  · have := cnt_loop_le M i body (Function.update (G a) i w) (R := R) (fun j hj => by
      simp only [Function.update_self] at hj
      rw [ht]; exact (hR j hj).2)
    simpa using this

/-- A counted loop `forN c t body` on stores `G n`. -/
theorem TB.forNG {M : ℕ} (c t : Fin k) (body : Prog k) (G : ℕ → Tape.Store k)
    (hstep : ∀ a w, run body (Function.update (G a) c w) = Function.update (G (a + 1)) c w)
    (s : Tape.Store k) (hs : Function.update s c (s t) = Function.update (G 0) c (s t))
    (hs0 : maxLen s ≤ M) {R : ℕ}
    (hM : ∀ j < (s t).length, maxLen (Function.update (G j) c ((s t).drop j)) ≤ M)
    (hR : ∀ j < (s t).length, TB M body (Function.update (G j) c ((s t).drop (j + 1))) R) :
    TB M (forN c t body) s (2 * M + 5 + (2 + (s t).length * (2 * M + 4 + R))) := by
  refine TB.seq (TB.prim _ hs0) ?_
  rw [run_copy, hs]
  have e : ∀ j, Nat.succ^[j] 0 = j := succ_iterate_zero
  refine TB.loopG c body G Nat.succ hstep 0 (s t) (fun j hj => ?_) (fun j hj => ?_)
  · rw [e]; exact hM j hj
  · rw [e]; exact hR j hj

theorem TB.noGrowLoop {M : ℕ} (i : Fin k) (body : Prog k) (hp : body.NoGrow)
    (hl : loopFreeB body = true) {s : Tape.Store k} (h : maxLen s ≤ M) :
    TB M (loop i body) s (2 + (s i).length * (2 * M + 4 + cntU M body)) :=
  ⟨maxLe_of_noGrow (loop i body) hp s h,
    cnt_loop_le M i body s fun j _ => cnt_le_cntU M body hl _⟩

theorem TB.skipZ {M : ℕ} (x y c : Fin k) {s : Tape.Store k} (h : maxLen s ≤ M) :
    TB M (skipZ x y c) s (2 * M + 5 + (2 + (s y).length * (4 * M + 8))) := by
  refine TB.seq (TB.prim _ h) ?_
  have := TB.noGrowLoop (M := M) c (ifBit x (nop x) (tl x)) rfl rfl
    (s := run (Prog.prim (.copy c y)) s) (maxLen_update_le _ _ _ h (length_le_maxLen s y |>.trans h))
  refine this.mono ?_
  simp only [run_copy, Function.update_self, cntU, nop, tl, Prim.pad]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem TB.dropBy {M : ℕ} (x y c : Fin k) {s : Tape.Store k} (h : maxLen s ≤ M) :
    TB M (dropBy x y c) s (2 * M + 5 + (2 + (s y).length * (4 * M + 7))) := by
  refine TB.seq (TB.prim _ h) ?_
  have := TB.noGrowLoop (M := M) c (tl x) rfl rfl
    (s := run (Prog.prim (.copy c y)) s) (maxLen_update_le _ _ _ h (length_le_maxLen s y |>.trans h))
  refine this.mono ?_
  simp only [run_copy, Function.update_self, cntU, tl, Prim.pad]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem TB.unaryB {src rem cnt' dst tmp : Fin k} (h1 : src ≠ rem) (h2 : src ≠ cnt')
    (h3 : src ≠ dst) (h4 : src ≠ tmp) (h5 : rem ≠ cnt') (h6 : rem ≠ dst) (h7 : rem ≠ tmp)
    (h8 : cnt' ≠ dst) (h9 : cnt' ≠ tmp) (h10 : dst ≠ tmp)
    (s : Tape.Store k) (hrem : s rem = []) (hcnt : s cnt' = []) (hdst : s dst = [])
    (htmp : s tmp = []) {M : ℕ} (hM : maxLen s ≤ M) (hv : bitsVal (s src) ≤ M) :
    TB M (unaryB src rem cnt' dst tmp) s (20 * ((s src).length + bitsVal (s src) + 1) * (M + 1)) :=
  ⟨maxLe_unaryB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 s hrem hcnt hdst htmp hM hv,
    cnt_unaryB_le h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 s hrem hcnt hdst htmp M⟩

theorem TB.loopNat {M : ℕ} (i : Fin k) (body : Prog k) (G : ℕ → Tape.Store k)
    (hstep : ∀ a w, run body (Function.update (G a) i w) = Function.update (G (a + 1)) i w)
    (w : List Bool) {R : ℕ}
    (hM : ∀ j < w.length, maxLen (Function.update (G j) i (w.drop j)) ≤ M)
    (hR : ∀ j < w.length, TB M body (Function.update (G j) i (w.drop (j + 1))) R) :
    TB M (loop i body) (Function.update (G 0) i w) (2 + w.length * (2 * M + 4 + R)) := by
  have e : ∀ j, Nat.succ^[j] 0 = j := succ_iterate_zero
  exact TB.loopG i body G Nat.succ hstep 0 w (fun j hj => by rw [e]; exact hM j hj)
    (fun j hj => by rw [e]; exact hR j hj)

/-- A counted loop appending `m` copies of `x` to `d` per round. -/
theorem TB.forNRep {M : ℕ} (c t d : Fin k) (body : Prog k) (x : Bool) (m : ℕ) (s : Tape.Store k)
    (hcd : c ≠ d)
    (hbody : ∀ v w, run body (Function.update (Function.update s d v) c w) =
      Function.update (Function.update s d (v ++ List.replicate m x)) c w)
    (hs0 : maxLen s ≤ M) (hd : (s d).length + (s t).length * m ≤ M) {R : ℕ}
    (hR : ∀ j < (s t).length, TB M body (Function.update (Function.update s d
      (s d ++ List.replicate (j * m) x)) c ((s t).drop (j + 1))) R) :
    TB M (forN c t body) s (2 * M + 5 + (2 + (s t).length * (2 * M + 4 + R))) := by
  have ht : (s t).length ≤ M := (length_le_maxLen s t).trans hs0
  refine TB.forNG c t body (fun n => Function.update s d (s d ++ List.replicate (n * m) x))
    (fun a w => by rw [hbody, List.append_assoc, ← List.replicate_add, Nat.succ_mul]) s
    (by simp) hs0 (fun j hj => ?_) hR
  refine maxLen_update_le _ _ _ (maxLen_update_le _ _ _ hs0 ?_) ?_
  · simp only [List.length_append, List.length_replicate]
    have : j * m ≤ (s t).length * m := Nat.mul_le_mul_right _ hj.le
    omega
  · simp only [List.length_drop]; omega

theorem TB.snoc {M : ℕ} (d : Fin k) (x : Bool) {s : Tape.Store k} (h : maxLen s ≤ M) :
    TB M (Prog.prim (.snoc d x)) s (2 * M + 5) := TB.prim _ h

/-- Doubling a word of ones. -/
theorem TB.dblL {M : ℕ} (d e : Fin k) (hed : e ≠ d) (s : Tape.Store k) (n : ℕ)
    (hd : s d = List.replicate n true) (he : s e = []) (hs0 : maxLen s ≤ M) (hn : 2 * n ≤ M) :
    TB M (ExpLUTTable.dbl d e) s (2 * M + 5 + (2 + n * (4 * M + 9))) := by
  have hnM : n ≤ M := by omega
  refine TB.seq (TB.prim _ hs0) ?_
  have hG : run (Prog.prim (.copy e d)) s =
      Function.update ((fun j => Function.update s d (List.replicate (n + j) true)) 0) e
        (List.replicate n true) := by
    rw [run_copy, hd]; simp only [Nat.add_zero]
    rw [← hd, Function.update_eq_self]
  rw [hG]
  have e1 : ∀ j, Nat.succ^[j] 0 = j := succ_iterate_zero
  have := TB.loopG (M := M) e (Prog.prim (.snoc d true))
    (fun j => Function.update s d (List.replicate (n + j) true)) Nat.succ (fun a w => by
      rw [run_prim]
      simp only [Prim.apply, Function.update_of_ne hed.symm, Function.update_self]
      rw [Function.update_comm hed.symm, Function.update_idem, Function.update_comm hed,
        ← List.replicate_succ']
      simp only [Nat.add_zero, Nat.add_succ]) 0 (List.replicate n true) (R := 2 * M + 5)
    (fun j hj => by
      rw [e1]
      refine maxLen_update_le _ _ _ (maxLen_update_le _ _ _ hs0 ?_) ?_ <;> simp at hj ⊢ <;> omega)
    (fun j hj => by
      rw [e1]
      refine TB.prim _ (maxLen_update_le _ _ _ (maxLen_update_le _ _ _ hs0 ?_) ?_) <;> simp at hj ⊢ <;> omega)
  refine this.mono ?_
  simp only [List.length_replicate]
  have : n * (2 * M + 4 + (2 * M + 5)) = n * (4 * M + 9) := by ring
  omega

/-- Doubling `|t|` times. -/
theorem TB.forNDbl {M : ℕ} (c t d e : Fin k) (hcd : c ≠ d) (hed : e ≠ d) (hce : c ≠ e)
    (s : Tape.Store k) (hc : s c = []) (he : s e = []) (n : ℕ) (hd : s d = List.replicate n true)
    (hs0 : maxLen s ≤ M) (hn : 2 ^ (s t).length * n ≤ M) :
    TB M (forN c t (ExpLUTTable.dbl d e)) s (2 * M + 5 + (2 + (s t).length * (2 * M + 4 +
      (2 * M + 5 + (2 + 2 ^ (s t).length * n * (4 * M + 9)))))) := by
  have ht : (s t).length ≤ M := (length_le_maxLen s t).trans hs0
  refine TB.forNG c t (ExpLUTTable.dbl d e) (fun j => Function.update s d (List.replicate (2 ^ j * n) true))
    (fun a w => by
      rw [run_dbl d e hed _ (by simp [hce.symm, Function.update_of_ne hed, he]) (2 ^ a * n)
        (by simp [hcd.symm])]
      rw [pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
      rw [Function.update_comm hcd, Function.update_idem, Function.update_comm hcd.symm]) s
    (by rw [pow_zero, Nat.one_mul, ← hd, Function.update_eq_self]) hs0 (fun j hj => ?_)
    (fun j hj => ?_)
  · have : 2 ^ j * n ≤ 2 ^ (s t).length * n :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hj.le)
    refine maxLen_update_le _ _ _ (maxLen_update_le _ _ _ hs0 ?_) ?_ <;> simp <;> omega
  · have h2 : 2 * (2 ^ j * n) ≤ 2 ^ (s t).length * n := by
      rw [← Nat.mul_assoc, ← pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hj)
    refine (TB.dblL d e hed _ (2 ^ j * n) (by simp [hcd.symm]) (by simp [hce.symm,
      Function.update_of_ne hed, he]) ?_ (by omega)).mono ?_
    · refine maxLen_update_le _ _ _ (maxLen_update_le _ _ _ hs0 ?_) ?_ <;> simp <;> omega
    · have : 2 ^ j * n ≤ 2 ^ (s t).length * n := by omega
      have := Nat.mul_le_mul_right (4 * M + 9) this
      omega

end

/-- Bounds the longest word of an update chain. -/
macro "mlen" : tactic =>
  `(tactic| repeat (first | (with_reducible refine maxLen_update_le (k := 48) _ _ _ ?_ ?_) |
    (with_reducible assumption)))

theorem subOne_eq' {S : ℕ} (hS : 0 < S) :
    (carryOp subBit (Component.bitsBE (Nat.size S) S)
      (List.replicate (Nat.size S) false ++ [true]).tail).2 = Component.bitsBE (Nat.size S) (S - 1) := by
  have := subOne_eq hS
  rwa [Component.length_bitsBE] at this

theorem TB_preA {S L : ℕ} (hS : 0 < S) (s : Tape.Store 48) (h0 : s 0 = Component.bitsBE (Nat.size S) S)
    (hL : maxLen s ≤ L) (hA : aw S ≤ L) :
    TB L preA s (30 * (2 * L + 5) + (2 + Nat.size S * (4 * L + 8))) := by
  have hsz : Nat.size S ≤ L := by rw [← Component.length_bitsBE (Nat.size S) S, ← h0]; exact (length_le_maxLen s 0).trans hL
  have hlS : (s 0).length ≤ L := (length_le_maxLen s 0).trans hL
  have hlt : S - 1 < 2 ^ Nat.size S := by have := Nat.lt_size_self S; omega
  have hA' : aw S = Nat.size (S - 1) + 8 := TableSpec.tableAddress_eq S hS
  simp only [preA, seqs]
  refine ⟨?_, ?_⟩
  · simp only [MaxLe]
    and_intros
    all_goals try refine maxLe_of_noGrow _ (by rfl) _ ?_
    all_goals try simp only [run_seq, cp, clr, Pm, run_copy, run_clear, run_prim, Prim.apply,
      run_skipZ (k := 48) 18 0 20 (by decide)]
    all_goals try usimp
    all_goals try simp only [MaxLe]
    all_goals mlen
    all_goals try simp only [h0, carryOp_oneOp_snd, Component.length_bitsBE, subOne_eq' hS,
      drop_lead_bitsBE hlt, carryOp_oneAllOp_snd]
    all_goals try simp only [length_carryOp, Component.length_bitsBE, List.length_tail, List.length_nil, List.length_append, List.length_drop,
      List.length_cons, List.length_replicate, List.length_singleton, zero_le]
    all_goals try omega
    all_goals done
  · generalize hz : skipZ (k := 48) 18 0 20 = z
    simp only [ComponentMachines.cnt.eq_1, ComponentMachines.cnt.eq_3, Pm, cp, clr, Prim.pad]
    have hc : ComponentMachines.cnt L z (run (cp 18 0 ⨾ cp 19 0 ⨾ Pm (Prim.carry oneOp 19 19) ⨾
        Pm (Prim.carry subBit 18 19) ⨾ clr 19) s) ≤ 2 * L + 5 + (2 + Nat.size S * (4 * L + 8)) := by
      rw [← hz]
      refine (TB.skipZ (M := L) 18 0 20 (s := run (cp 18 0 ⨾ cp 19 0 ⨾ Pm (Prim.carry oneOp 19 19) ⨾
        Pm (Prim.carry subBit 18 19) ⨾ clr 19) s) ?_).2.trans ?_
      · simp only [run_seq, cp, clr, Pm, run_copy, run_clear, run_prim, Prim.apply]
        usimp
        mlen
        all_goals simp only [h0, carryOp_oneOp_snd, Component.length_bitsBE, subOne_eq' hS,
          length_carryOp, List.length_tail, List.length_append, List.length_replicate,
          List.length_singleton, List.length_nil]
        all_goals omega
      · simp only [run_seq, cp, clr, Pm, run_copy, run_clear, run_prim, Prim.apply]
        usimp
        rw [h0, Component.length_bitsBE]
    simp only [run_seq, Pm, cp, clr] at hc
    generalize ComponentMachines.cnt L z (run (Prog.prim (Prim.clear 19)) (run (Prog.prim
      (Prim.carry subBit 18 19)) (run (Prog.prim (Prim.carry oneOp 19 19)) (run (Prog.prim
      (Prim.copy 19 0)) (run (Prog.prim (Prim.copy 18 0)) s))))) = X at hc ⊢
    clear * - hc
    omega

theorem TB_preB {A L : ℕ} (s : Tape.Store 48) (h8 : s 8 = List.replicate A true)
    (hL : maxLen s ≤ L) (hA : A + 1 ≤ L) : TB L preB s (6 * (2 * L + 5)) := by
  simp only [preB, seqs]
  refine ⟨?_, ?_⟩
  · simp only [MaxLe]
    and_intros
    all_goals try simp only [run_seq, cp, clr, Pm, run_copy, run_clear, run_prim, Prim.apply]
    all_goals try usimp
    all_goals mlen
    all_goals simp only [h8, carryOp_zeroOp_snd, carryOp_oneOp_snd, length_carryOp,
      List.length_tail, List.length_append, List.length_replicate, List.length_singleton]
    all_goals omega
  · simp only [ComponentMachines.cnt.eq_1, ComponentMachines.cnt.eq_3, Pm, cp, Prim.pad]
    omega

theorem TB_preS {S L : ℕ} (hS : 0 < S) (s : Tape.Store 48) (h0 : s 0 = Component.bitsBE (Nat.size S) S)
    (h7 : s 7 = List.replicate (aw S + 1) true) (hL : maxLen s ≤ L) (hA : aw S + 1 ≤ L) :
    TB L preS s (4 * (2 * L + 5) + 2 * (2 + (aw S + 1) * (6 * L + 12))) := by
  have hsz := size_le_aw hS
  have hl0 : (s 0).length = Nat.size S := by rw [h0, Component.length_bitsBE]
  simp only [preS, seqs]
  set G : ℕ → Tape.Store 48 := fun j =>
    Function.update (Function.update s 11 (List.replicate j false ++ s 0)) 21 [] with hG
  have e3 : run (cp 11 0 ⨾ cp 20 7 ⨾ dropBy 20 0 21) s =
      Function.update (G 0) 20 ((s 7).drop (s 0).length) := by
    simp only [run_seq, cp, run_copy]
    rw [run_dropBy _ _ _ (by decide)]
    usimp
    simp only [hG, List.replicate_zero, List.nil_append]
    ufin
  have hloop : TB L (loop 20 (Pm (.cons 11 false))) (run (cp 11 0 ⨾ cp 20 7 ⨾ dropBy 20 0 21) s)
      (2 + (aw S + 1) * (2 * L + 4 + (2 * L + 5))) := by
    rw [e3]
    have hw : ((s 7).drop (s 0).length).length ≤ aw S + 1 := by
      rw [List.length_drop, h7, List.length_replicate]; omega
    refine (TB.loopNat 20 _ G (fun a w => ?_) _ (fun j hj => ?_) (fun j hj => TB.prim _ ?_)).mono ?_
    · rw [run_prim]; simp only [Pm, Prim.apply, hG]; usimp
      rw [List.replicate_succ, List.cons_append]; ufin
    · simp only [hG]; mlen
      all_goals simp only [List.length_append, List.length_replicate, List.length_drop, h7,
        List.length_nil] at hj ⊢
      all_goals omega
    · simp only [hG]; mlen
      all_goals simp only [List.length_append, List.length_replicate, List.length_drop, h7,
        List.length_nil] at hj ⊢
      all_goals omega
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hw) _
  refine (TB.seq (TB.prim _ hL) (TB.seq (TB.prim _ ?_) (TB.seq ((TB.dropBy (M := L) 20 0 21
    (s := run (cp 20 7) (run (cp 11 0) s)) ?_).mono (R' := 2 * L + 5 + (2 + (aw S + 1) * (4 * L + 7))) ?_)
    hloop))).mono ?_
  · simp only [cp, run_copy]; mlen; exact (length_le_maxLen s _).trans hL
  · simp only [cp, run_copy]; usimp; mlen <;> exact (length_le_maxLen s _).trans hL
  · simp only [cp, run_copy]; usimp
    rw [hl0]
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) _
  · have : (aw S + 1) * (2 * L + 4 + (2 * L + 5)) ≤ (aw S + 1) * (6 * L + 12) :=
      Nat.mul_le_mul_left _ (by omega)
    have : (aw S + 1) * (4 * L + 7) ≤ (aw S + 1) * (6 * L + 12) := Nat.mul_le_mul_left _ (by omega)
    omega

/-- Evaluates the runs of straight blocks to update chains. -/
macro "rsimp" : tactic => `(tactic| (simp only [run_seq, cp, clr, Pm, run_copy, run_clear, run_prim,
  Prim.apply] <;> try usimp))

set_option maxHeartbeats 1000000 in
theorem TB_preC {S L : ℕ} (hS : 0 < S) (s : Tape.Store 48) (h0 : s 0 = Component.bitsBE (Nat.size S) S)
    (h19 : s 19 = []) (h20 : s 20 = []) (h12 : s 12 = []) (h21 : s 21 = [])
    (hL : maxLen s ≤ L) (hA : aw S + 1 ≤ L) (hC : 256 * S ≤ L) :
    TB L preC s (10 * (2 * L + 5) + 20 * (aw S + 256 * S + 2) * (L + 1)) := by
  have hsz := size_le_aw hS
  have hA' : aw S = Nat.size (S - 1) + 8 := TableSpec.tableAddress_eq S hS
  have h8 : Nat.size S + 8 ≤ L := by
    have : Nat.size S ≤ Nat.size (S - 1) + 1 := by
      have h1 := Nat.lt_size_self (S - 1)
      exact Nat.size_le.mpr (by rw [pow_succ]; omega)
    omega
  set w8 := Component.bitsBE (Nat.size S) S ++ [false] ++ [false] ++ [false] ++ [false] ++ [false] ++
    [false] ++ [false] ++ [false] with hw8
  have hv : bitsVal w8 = 256 * S := by
    simp only [hw8, bitsVal_append_one, bitsVal_bitsBE_size, Bool.toNat_false, Nat.add_zero]; ring
  have hl8 : w8.length = Nat.size S + 8 := by simp [hw8, Component.length_bitsBE]
  have hu : run (unaryB 18 19 20 12 21) (Function.update s 18 w8) =
      Function.update (Function.update s 18 w8) 12 (List.replicate (256 * S) true) := by
    rw [run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) _ (by usimp; exact h19) (by usimp; exact h20)
      (by usimp; exact h12) (by usimp; exact h21)]
    usimp; rw [hv]
  simp only [preC, seqs]
  refine (TB.seq (TB.prim _ hL) (TB.seq (TB.prim _ ?_) (TB.seq (TB.prim _ ?_) (TB.seq
    (TB.prim _ ?_) (TB.seq (TB.prim _ ?_) (TB.seq (TB.prim _ ?_) (TB.seq (TB.prim _ ?_)
    (TB.seq (TB.prim _ ?_) (TB.seq (TB.prim _ ?_) (TB.seq (TB.unaryB (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) _ ?_ ?_ ?_ ?_ ?_ ?_) (TB.prim _ ?_))))))))))).mono ?_
  all_goals try rsimp
  all_goals try rw [h0]
  all_goals try rw [← hw8]
  all_goals try rw [hu]
  all_goals try usimp
  all_goals try mlen
  all_goals try simp only [hv, hl8, h0, Component.length_bitsBE, List.length_append, List.length_singleton,
    List.length_replicate, List.length_nil, zero_le]
  all_goals try (clear * - h8 hC; omega)
  have h8' : Nat.size S + 8 ≤ aw S + 1 := by
    have : Nat.size S ≤ Nat.size (S - 1) + 1 := by
      have h1 := Nat.lt_size_self (S - 1)
      exact Nat.size_le.mpr (by rw [pow_succ]; omega)
    omega
  have : 20 * (Nat.size S + 8 + 256 * S + 1) * (L + 1) ≤ 20 * (aw S + 256 * S + 2) * (L + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  clear * - this
  omega

theorem TB_preP {A C L : ℕ} (s : Tape.Store 48) (h8 : s 8 = List.replicate A true)
    (h12 : s 12 = List.replicate C true) (h13 : s 13 = []) (h20 : s 20 = []) (h21 : s 21 = [])
    (hL : maxLen s ≤ L) (hP : 2 ^ A ≤ L) :
    TB L preP s (2 * L + 5 + ((2 * L + 5 + (2 + A * (2 * L + 4 + (2 * L + 5 +
      (2 + 2 ^ A * 1 * (4 * L + 9)))))) + (2 * L + 5 + (2 + C * (4 * L + 7))))) := by
  simp only [preP, seqs]
  have hf : run (forN 20 8 (dbl 13 21)) (run (Pm (.cons 13 true)) s) =
      Function.update s 13 (List.replicate (2 ^ A) true) := by
    rsimp
    rw [run_forN_dbl 20 8 13 21 _ (by decide) (by decide) (by decide) (by usimp; exact h20)
      (by usimp; exact h21) 1 (by usimp; rw [h13]; rfl)]
    usimp; rw [h8, List.length_replicate, Nat.mul_one]
  have e8 : (run (Pm (.cons 13 true)) s 8).length = A := by rsimp; rw [h8, List.length_replicate]
  refine TB.seq (TB.prim _ hL) (TB.seq ((TB.forNDbl 20 8 13 21 (by decide) (by decide)
    (by decide) _ ?_ ?_ 1 ?_ ?_ ?_).mono ?_) ((TB.dropBy 13 12 20 ?_).mono ?_))
  · rsimp; exact h20
  · rsimp; exact h21
  · rsimp; rw [h13]; rfl
  · rsimp; mlen; simp [h13]; have := (Nat.one_le_two_pow (n := A)); omega
  · rw [e8]; omega
  · rw [e8]
  · rw [hf]; mlen; simp; exact hP
  · rw [hf]; usimp; rw [h12, List.length_replicate]

theorem TB_preU {b L : ℕ} (s : Tape.Store 48) (h1 : s 1 = Component.bitsBE (Nat.size b) b)
    (h19 : s 19 = []) (h20 : s 20 = []) (h17 : s 17 = []) (h21 : s 21 = []) (h14 : s 14 = [])
    (hL : maxLen s ≤ L) (hb : 2 ^ b ≤ L) :
    TB L preU s (20 * (Nat.size b + b + 1) * (L + 1) + (2 * L + 5 + (2 * L + 5 +
      (2 + b * (2 * L + 4 + (2 * L + 5 + (2 + 2 ^ b * 1 * (4 * L + 9)))))))) := by
  simp only [preU, seqs]
  have hbl : b ≤ L := (Nat.lt_two_pow_self).le.trans hb
  have hu : run (unaryB 1 19 20 17 21) s = Function.update s 17 (List.replicate b true) := by
    rw [run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) _ h19 h20 h17 h21, h1, bitsVal_bitsBE_size]
  refine TB.seq ((TB.unaryB (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) s h19 h20 h17 h21 hL ?_).mono ?_)
    (TB.seq (TB.prim _ ?_) ((TB.forNDbl 20 17 14 21 (by decide) (by decide) (by decide) _ ?_ ?_ 1
      ?_ ?_ ?_).mono ?_))
  · rw [h1, bitsVal_bitsBE_size]; exact hbl
  · rw [h1, bitsVal_bitsBE_size, Component.length_bitsBE]
  · rw [hu]; mlen; simp; exact hbl
  all_goals try rw [hu]
  all_goals try rsimp
  · exact h20
  · exact h21
  · rw [h14]; rfl
  · have := Nat.one_le_two_pow (n := b)
    mlen <;> simp [h14] <;> omega
  · simp only [List.length_replicate]; omega
  · simp only [List.length_replicate, le_refl]

theorem TB_preZ {b L : ℕ} (s : Tape.Store 48) (h17 : s 17 = List.replicate b true)
    (hL : maxLen s ≤ L) : TB L preZ s (2 * L + 5 + (2 * L + 5)) := by
  simp only [preZ, seqs]
  refine TB.seq (TB.prim _ hL) (TB.prim _ ?_)
  rsimp; mlen; rw [h17]; exact (length_le_maxLen s 17).trans hL |>.trans' (by rw [h17])

theorem TB_preT {T L : ℕ} (s : Tape.Store 48) (h2 : s 2 = Component.bitsBE (Nat.size T) T)
    (h19 : s 19 = []) (h20 : s 20 = []) (h15 : s 15 = []) (h21 : s 21 = [])
    (hL : maxLen s ≤ L) (hT : T ≤ L) :
    TB L preT s (20 * (Nat.size T + T + 1) * (L + 1)) := by
  refine (TB.unaryB (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) s h19 h20 h15 h21 hL ?_).mono ?_
  · rw [h2, bitsVal_bitsBE_size]; exact hT
  · rw [h2, bitsVal_bitsBE_size, Component.length_bitsBE]

/-- The charged time of `forN c t (snoc d x)`. -/
abbrev rIn (L n : ℕ) : ℕ := 2 * L + 5 + (2 + n * (2 * L + 4 + (2 * L + 5)))

/-- The charged time of a counted loop of `n` rounds of cost `R`. -/
abbrev rOut (L n R : ℕ) : ℕ := 2 * L + 5 + (2 + n * (2 * L + 4 + R))

theorem TB_forN_snoc {L : ℕ} (c t d : Fin 48) (hcd : c ≠ d) (x : Bool) (s : Tape.Store 48)
    (hc : s c = []) (hL : maxLen s ≤ L) (hd : (s d).length + (s t).length ≤ L) :
    TB L (forN c t (Prog.prim (.snoc d x))) s (rIn L (s t).length) := by
  refine (TB.forNRep c t d _ x 1 s hcd (fun v w => run_snoc_rep c d x s hcd v w) hL
    (by rw [Nat.mul_one]; exact hd) (fun j hj => TB.prim _ ?_))
  refine maxLen_update_le _ _ _ (maxLen_update_le _ _ _ hL ?_) ?_ <;>
    simp only [List.length_append, List.length_replicate, List.length_drop, Nat.mul_one] <;> omega

theorem TB_preTab {T W b L : ℕ} (s : Tape.Store 48) (h15 : s 15 = List.replicate T true)
    (h14 : s 14 = List.replicate W true) (h17 : s 17 = List.replicate b true)
    (h42 : s 42 = []) (h43 : s 43 = []) (h44 : s 44 = []) (h33 : s 33 = [])
    (hL : maxLen s ≤ L) (hT : T * (W * b) ≤ L) :
    TB L preTab s (rOut L T (rOut L W (rIn L b))) := by
  have e15 : (s 15).length = T := by rw [h15, List.length_replicate]
  have hTL : T ≤ L := by rw [← e15]; exact (length_le_maxLen s 15).trans hL
  have hWL : W ≤ L := by
    have := (length_le_maxLen s 14).trans hL; rwa [h14, List.length_replicate] at this
  rw [preTab, ← e15]
  refine TB.forNRep 42 15 33 _ false (W * b) s (by decide) (fun v w => by
    rw [run_forN_rep 43 14 33 _ false b _ (by usimp; exact h43) (by decide) (fun v' w' => by
      rw [run_forN_rep 44 17 33 _ false 1 _ (by usimp; exact h44) (by decide)
        (fun v'' w'' => run_snoc_rep 44 33 false _ (by decide) v'' w'')]
      usimp
      rw [h17, List.length_replicate, Nat.mul_one]
      ufin)]
    usimp
    rw [h14, List.length_replicate]
    ufin) hL (by rw [h33, e15]; simpa using hT) (fun j hj => ?_)
  have hjW : j * (W * b) + W * b ≤ T * (W * b) := by
    rw [e15] at hj; have := Nat.mul_le_mul_right (W * b) hj; rw [Nat.succ_mul] at this; omega
  set X := Function.update (Function.update s 33 (s 33 ++ List.replicate (j * (W * b)) false)) 42
    ((s 15).drop (j + 1)) with hX
  have hXL : maxLen X ≤ L := by
    refine maxLen_update_le _ _ _ (maxLen_update_le _ _ _ hL ?_) ?_ <;>
      simp only [h33, List.length_append, List.length_replicate, List.length_drop, List.length_nil,
        e15] <;> omega
  have eX14 : (X 14).length = W := by simp [hX, h14]
  rw [← eX14]
  refine TB.forNRep 43 14 33 _ false b X (by decide) (fun v' w' => by
      rw [run_forN_rep 44 17 33 _ false 1 _ (by simp [hX, h44]) (by decide)
        (fun v'' w'' => run_snoc_rep 44 33 false _ (by decide) v'' w'')]
      simp only [hX]; usimp
      rw [h17, List.length_replicate, Nat.mul_one]
      ufin) hXL (by simp [hX, h33, h14]; omega) (fun i hi => ?_)
  rw [eX14] at hi
  have hib : i * b + b ≤ W * b := by
    have := Nat.mul_le_mul_right b hi; rw [Nat.succ_mul] at this; omega
  have e17 : (s 17).length = b := by rw [h17, List.length_replicate]
  set Y := Function.update (Function.update X 33 (X 33 ++ List.replicate (i * b) false)) 43
    ((X 14).drop (i + 1)) with hY
  have : (Y 17).length = b := by simp [hY, hX, h17]
  rw [← this]
  refine TB_forN_snoc 44 17 33 (by decide) false Y (by simp [hY, hX, h44]) ?_ ?_
  · refine maxLen_update_le _ _ _ (maxLen_update_le _ _ _ hXL ?_) ?_ <;>
      simp [hX, h33, h14] <;> nlinarith
  · simp [hY, hX, h33, h17]; omega

theorem TB_preR {C A1 L : ℕ} (s : Tape.Store 48) (h12 : s 12 = List.replicate C true)
    (h7 : s 7 = List.replicate A1 true) (h43 : s 43 = []) (h44 : s 44 = []) (h34 : s 34 = [])
    (hL : maxLen s ≤ L) (hC : C * A1 ≤ L) :
    TB L preR s (rOut L C (rIn L A1)) := by
  have e12 : (s 12).length = C := by rw [h12, List.length_replicate]
  have hCL : C ≤ L := by rw [← e12]; exact (length_le_maxLen s 12).trans hL
  rw [preR, ← e12]
  refine TB.forNRep 43 12 34 _ false A1 s (by decide) (fun v w => by
    rw [run_forN_rep 44 7 34 _ false 1 _ (by usimp; exact h44) (by decide)
      (fun v'' w'' => run_snoc_rep 44 34 false _ (by decide) v'' w'')]
    usimp
    rw [h7, List.length_replicate, Nat.mul_one]
    ufin) hL (by rw [h34, e12]; simpa using hC) (fun j hj => ?_)
  rw [e12] at hj
  have hjA : j * A1 + A1 ≤ C * A1 := by
    have := Nat.mul_le_mul_right A1 hj; rw [Nat.succ_mul] at this; omega
  set X := Function.update (Function.update s 34 (s 34 ++ List.replicate (j * A1) false)) 43
    ((s 12).drop (j + 1)) with hX
  have : (X 7).length = A1 := by simp [hX, h7]
  rw [← this]
  refine TB_forN_snoc 44 7 34 (by decide) false X (by simp [hX, h44]) ?_ ?_
  · refine maxLen_update_le _ _ _ (maxLen_update_le _ _ _ hL ?_) ?_ <;>
      simp [h34, e12] <;> omega
  · simp [hX, h34, h7]; nlinarith

theorem TB_preD {L : ℕ} (s : Tape.Store 48) (h26 : s 26 = []) (h27 : s 27 = []) (h28 : s 28 = [])
    (h29 : s 29 = []) (hL : maxLen s ≤ L) (h1 : 1 ≤ L) : TB L preD s (10 * (2 * L + 5)) := by
  simp only [preD, seqs]
  refine ⟨?_, ?_⟩
  · simp only [MaxLe]
    and_intros
    all_goals try rsimp
    all_goals mlen
    all_goals try simp only [h26, h27, h28, h29, carryOp_zeroOp_snd, carryOp_oneOp_snd,
      length_carryOp, List.length_tail, List.length_append, List.length_replicate,
      List.length_singleton, List.length_cons, List.length_nil]
    all_goals try exact (length_le_maxLen s _).trans hL
    all_goals omega
  · simp only [ComponentMachines.cnt.eq_1, ComponentMachines.cnt.eq_3, Pm, cp, Prim.pad]
    omega

/-! ### The prelude -/

theorem eight_le_aw {S : ℕ} (hS : 0 < S) : 8 ≤ aw S := by
  rw [show aw S = Nat.size (S - 1) + 8 from TableSpec.tableAddress_eq S hS]; omega

set_option maxHeartbeats 4000000 in
/-- The time of the prelude, against the words `L` long. -/
theorem time_pre_L {S : ℕ} (hS : 0 < S) (b T M Wl : ℕ) (W : List Bool) (l : ℕ) (L : ℕ)
    (hL0 : maxLen (ofList (I0 S b T M Wl W l) : Tape.Store 48) ≤ L)
    (hAL : aw S + 1 ≤ L) (hCL : 256 * S ≤ L) (hPL : 2 ^ aw S ≤ L) (hbL : 2 ^ b ≤ L) (hTL : T ≤ L)
    (hTab : T * (2 ^ b * b) ≤ L) (hR : 256 * S * (aw S + 1) ≤ L) (hWl : Wl ≤ L) (h1 : 1 ≤ L) :
    exactTime pre (ofList (I0 S b T M Wl W l)) ≤
      (30 * (2 * L + 5) + (2 + Nat.size S * (4 * L + 8))) +
      (6 * (2 * L + 5) + ((4 * (2 * L + 5) + 2 * (2 + (aw S + 1) * (6 * L + 12))) +
      ((10 * (2 * L + 5) + 20 * (aw S + 256 * S + 2) * (L + 1)) +
      ((2 * L + 5 + ((2 * L + 5 + (2 + aw S * (2 * L + 4 + (2 * L + 5 +
        (2 + 2 ^ aw S * 1 * (4 * L + 9)))))) + (2 * L + 5 + (2 + 256 * S * (4 * L + 7))))) +
      ((20 * (Nat.size b + b + 1) * (L + 1) + (2 * L + 5 + (2 * L + 5 +
        (2 + b * (2 * L + 4 + (2 * L + 5 + (2 + 2 ^ b * 1 * (4 * L + 9)))))))) +
      ((2 * L + 5 + (2 * L + 5)) +
      (20 * (Nat.size T + T + 1) * (L + 1) +
      (rOut L T (rOut L (2 ^ b) (rIn L b)) +
      ((2 * L + 5) +
      (rOut L (256 * S) (rIn L (aw S + 1)) +
      10 * (2 * L + 5))))))))))) := by
  set s0 : Tape.Store 48 := ofList (I0 S b T M Wl W l) with hs0
  have hb2 : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
  have hP1 : 1 ≤ 2 ^ aw S := Nat.one_le_two_pow
  simp only [pre, seqs, exactTime_seq]
  rw [run_preA hS _ rfl]
  rw [run_preB (aw S) _ (by usimp <;> rfl)]
  rw [run_preS hS _ (by usimp <;> rfl) (by usimp <;> rfl)]
  rw [run_preC _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)
    (by usimp <;> rfl)]
  rw [run_preP _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)
    (by usimp <;> rfl)]
  rw [run_preU _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)
    (by usimp <;> rfl) (by usimp <;> rfl)]
  rw [run_preZ _ (by usimp <;> rfl)]
  rw [run_preT _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)
    (by usimp <;> rfl)]
  rw [run_preTab _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)
    (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)]
  rw [run_tail]
  rw [run_preR _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)
    (by usimp <;> rfl)]
  refine Nat.add_le_add (TB_preA hS s0 rfl hL0 (by omega)).time (Nat.add_le_add
    (TB_preB _ (by usimp <;> rfl) ?_ hAL).time (Nat.add_le_add
    (TB_preS hS _ (by usimp <;> rfl) (by usimp <;> rfl) ?_ hAL).time (Nat.add_le_add
    (TB_preC hS _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)
      (by usimp <;> rfl) ?_ hAL hCL).time (Nat.add_le_add
    (TB_preP _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)
      (by usimp <;> rfl) ?_ hPL).time (Nat.add_le_add
    (TB_preU _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)
      (by usimp <;> rfl) (by usimp <;> rfl) ?_ hbL).time (Nat.add_le_add
    (TB_preZ _ (by usimp <;> rfl) ?_).time (Nat.add_le_add
    (TB_preT _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)
      (by usimp <;> rfl) ?_ hTL).time (Nat.add_le_add
    (TB_preTab _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)
      (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) ?_ hTab).time (Nat.add_le_add
    (TB.prim _ ?_).time (Nat.add_le_add
    (TB_preR _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)
      (by usimp <;> rfl) ?_ hR).time
    (TB_preD _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) ?_
      h1).time))))))))))
  all_goals mlen
  all_goals try usimp
  all_goals try simp only [List.length_replicate, List.length_append, List.length_singleton,
    List.length_nil, List.length_tail, zero_le, Component.length_bitsBE]
  all_goals have hTab' : T * 2 ^ b * b ≤ L := by rw [Nat.mul_assoc]; exact hTab
  all_goals try (clear * - hAL hCL hPL hbL hTL hTab' hR hb2 hP1 hWl; omega)
  all_goals done

end TableTM

end AdvancedCryptography.ExpLUT.Arch
