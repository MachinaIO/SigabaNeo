import SigabaNeoStd.Machines.ComponentMachine.Basic

/-!
# From binary to unary

Parameters reach a machine in binary, while the loops of the tape language run once per bit of a
counter word. `unaryB src rem cnt dst tmp` writes on the blank tape `dst` the word of
`bitsVal (s src)` bits `true` (`run_unaryB`), reading the bits of `src` most significant first and
doubling: `dst := dst ++ dst`, then append the bit. The tapes `rem`, `cnt`, `tmp` are blank scratch
tapes, blank again at the end.

It branches on the bits of `rem`, a copy of `src`: with `src` and `rem` public (`ObP`), its time
depends only on the word lengths and on the value of `src` (`obp_unaryB`).
-/

namespace SigabaNeo.ComponentMachines

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog

variable {k : ℕ}

/-- The doubling round. -/
def unaryBody (rem dst tmp : Fin k) : Prog k :=
  .seq (.prim (.copy tmp dst)) (.seq (.loop tmp (.prim (.snoc dst true)))
    (.seq (.ifBit rem (.prim (.snoc dst true)) (.prim (.tail tmp))) (.prim (.tail rem))))

/-- `dst := 1^(bitsVal src)`, through the blank scratch tapes `rem`, `cnt`, `tmp`. -/
def unaryB (src rem cnt dst tmp : Fin k) : Prog k :=
  .seq (.prim (.copy rem src)) (.seq (.prim (.copy cnt src)) (.loop cnt (unaryBody rem dst tmp)))

section

variable {src rem cnt dst tmp : Fin k}

theorem wf_unaryB (h1 : cnt ≠ rem) (h2 : cnt ≠ dst) (h3 : cnt ≠ tmp) (h4 : tmp ≠ dst) :
    (unaryB src rem cnt dst tmp).WF := by
  simp [Prog.WF, unaryB, unaryBody, Prog.Preserves, Prim.writes, h1, h2, h3, h4, h1.symm, h2.symm,
    h3.symm, h4.symm]

theorem coinFree_unaryB : (unaryB src rem cnt dst tmp).CoinFree := rfl

/-- The time of `unaryB` depends only on word lengths and on the public words of `src`, `rem`. -/
theorem obp_unaryB {P : Finset (Fin k)} (hs : src ∈ P) (hr : rem ∈ P) (hc : cnt ∉ P)
    (hd : dst ∉ P) (ht : tmp ∉ P) : ObP P (unaryB src rem cnt dst tmp) := by
  refine .seq (.prim' (by simp [primAgree, hs])) (.seq (.prim' (by simp [primAgree, hc]))
    (.loop _ (.seq (.prim' (by simp [primAgree, ht])) (.seq (.loop _ (.prim' trivial))
      (.seq (.ifBitP _ hr (.prim' trivial) (.prim' trivial)) (.prim' trivial))))))

theorem run_inner (htd : tmp ≠ dst) (X : Store k) (w : List Bool) (d : ℕ) :
    run (.loop tmp (.prim (.snoc dst true)))
        (Function.update (Function.update X dst (List.replicate d true)) tmp w) =
      Function.update (Function.update X dst (List.replicate (d + w.length) true)) tmp [] := by
  have := run_loop_iter (σ := ℕ) tmp (.prim (.snoc dst true))
    (fun d => Function.update X dst (List.replicate d true)) (· + 1) (fun _ => True)
    (fun a w _ => by
      funext t
      by_cases h : t = dst
      · subst h
        simp [run_prim, Prim.apply, Function.update_of_ne htd.symm, List.replicate_succ']
      · by_cases h' : t = tmp
        · subst h'; simp [run_prim, Prim.apply, h]
        · simp [run_prim, Prim.apply, h, h'])
    (fun _ _ => trivial) w d trivial
  have hi : ∀ n d, (fun x => x + 1)^[n] d = d + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro d; rw [Function.iterate_succ_apply', ih]; ring
  rw [this, hi]

/-- The store after `j` rounds of `unaryB`, without the counter. -/
def unaryG (s : Store k) (rem dst : Fin k) (S : List Bool) (j : ℕ) : Store k :=
  Function.update (Function.update s rem (S.drop j)) dst (List.replicate (bitsVal (S.take j)) true)

theorem run_unaryBody (h1 : src ≠ rem) (h2 : src ≠ cnt) (h3 : src ≠ dst) (h4 : src ≠ tmp)
    (h5 : rem ≠ cnt) (h6 : rem ≠ dst) (h7 : rem ≠ tmp) (h8 : cnt ≠ dst) (h9 : cnt ≠ tmp)
    (h10 : dst ≠ tmp) (s : Store k) (hrem : s rem = []) (hcnt : s cnt = []) (hdst : s dst = [])
    (htmp : s tmp = []) :
    ∀ j w, j < (s src).length →
      run (unaryBody rem dst tmp) (Function.update (unaryG s rem dst (s src) j) cnt w) =
        Function.update (unaryG s rem dst (s src) (j + 1)) cnt w := by
  set S := s src
  let G : ℕ → Store k := unaryG s rem dst S
  intro j w hj
  simp only [unaryBody, run_seq, run_prim]
  -- copy tmp dst
  have e1 : (Prim.copy tmp dst).apply (Function.update (G j) cnt w) =
      Function.update (Function.update (Function.update (G j) cnt w) dst
        (List.replicate (bitsVal (S.take j)) true)) tmp
        (List.replicate (bitsVal (S.take j)) true) := by
    funext t
    simp only [Prim.apply, G, unaryG]
    by_cases ht : t = tmp
    · subst ht; simp [h10.symm, h8.symm, h10]
    · by_cases hd : t = dst
      · subst hd; simp [ht, h8.symm]
      · simp [ht, hd]
  rw [e1, run_inner h10.symm, Nat.add_comm, List.length_replicate]
  simp only [run_ifBit]
  have hb : hd ((Function.update (Function.update (Function.update (G j) cnt w) dst
      (List.replicate (bitsVal (S.take j) + bitsVal (S.take j)) true)) tmp []) rem) =
      hd (S.drop j) := by
    simp [G, unaryG, h7, h6, h5, Function.update_of_ne]
  have hv := bitsVal_take_succ hj
  funext t
  split_ifs with hbit
  · rw [hb] at hbit
    simp only [run_prim, Prim.apply, G, unaryG, hv]
    by_cases hr : t = rem
    · subst hr; simp [h7, h6, h5, List.tail_drop]
    · by_cases hd' : t = dst
      · subst hd'; simp [hr, h10, h8.symm, hbit, List.replicate_succ', two_mul]
      · by_cases ht : t = tmp
        · subst ht; simp [hr, hd', htmp, h9.symm, h4.symm]
        · by_cases hc : t = cnt
          · subst hc; simp [hr, hd', ht]
          · simp [hr, hd', ht, hc]
  · rw [hb] at hbit
    simp only [run_prim, Prim.apply, G, unaryG, hv]
    have hbit' : (hd (S.drop j)).toNat = 0 := by simp [Bool.eq_false_iff.mpr hbit]
    by_cases hr : t = rem
    · subst hr; simp [h7, h6, h5, List.tail_drop]
    · by_cases hd' : t = dst
      · subst hd'; simp [hr, h10, h8.symm, hbit', two_mul]
      · by_cases ht : t = tmp
        · subst ht; simp [hr, hd', htmp, h9.symm, h4.symm]
        · by_cases hc : t = cnt
          · subst hc; simp [hr, hd', ht]
          · simp [hr, hd', ht, hc]

/-- The stores of the rounds of `unaryB`. -/
theorem iter_unaryB (h1 : src ≠ rem) (h2 : src ≠ cnt) (h3 : src ≠ dst) (h4 : src ≠ tmp)
    (h5 : rem ≠ cnt) (h6 : rem ≠ dst) (h7 : rem ≠ tmp) (h8 : cnt ≠ dst) (h9 : cnt ≠ tmp)
    (h10 : dst ≠ tmp) (s : Store k) (hrem : s rem = []) (hcnt : s cnt = []) (hdst : s dst = [])
    (htmp : s tmp = []) :
    ∀ j ≤ (s src).length, (roundStep cnt (unaryBody rem dst tmp))^[j]
      (Function.update (unaryG s rem dst (s src) 0) cnt (s src)) =
        Function.update (unaryG s rem dst (s src) j) cnt ((s src).drop j) := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega), roundStep, Tape.tailAt,
      Function.update_self, Function.update_idem, List.tail_drop]
    exact run_unaryBody h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 s hrem hcnt hdst htmp j _ (by omega)

/-- **Binary to unary.** -/
theorem run_unaryB (h1 : src ≠ rem) (h2 : src ≠ cnt) (h3 : src ≠ dst) (h4 : src ≠ tmp)
    (h5 : rem ≠ cnt) (h6 : rem ≠ dst) (h7 : rem ≠ tmp) (h8 : cnt ≠ dst) (h9 : cnt ≠ tmp)
    (h10 : dst ≠ tmp) (s : Store k) (hrem : s rem = []) (hcnt : s cnt = []) (hdst : s dst = [])
    (htmp : s tmp = []) :
    run (unaryB src rem cnt dst tmp) s =
      Function.update s dst (List.replicate (bitsVal (s src)) true) := by
  have hiter := iter_unaryB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 s hrem hcnt hdst htmp
  set S := s src
  let G : ℕ → Store k := unaryG s rem dst S
  have hstart : run (.seq (.prim (.copy rem src)) (.prim (.copy cnt src))) s =
      Function.update (G 0) cnt S := by
    funext t
    simp only [run_seq, run_prim, Prim.apply, G, unaryG, List.drop_zero, List.take_zero]
    by_cases hc : t = cnt
    · subst hc; simp only [Function.update_self]; exact (Function.update_of_ne h1 _ _).trans rfl
    · by_cases hr : t = rem
      · subst hr; simp [hc, h1.symm, h6] <;> rfl
      · by_cases hd' : t = dst
        · subst hd'; simp [hc, hr, hdst, bitsVal]
        · simp [hc, hr, hd']
  have e : run (unaryB src rem cnt dst tmp) s =
      run (.loop cnt (unaryBody rem dst tmp)) (Function.update (G 0) cnt S) := by
    rw [← hstart]; rfl
  rw [e, run_loop_roundStep, Function.update_self, hiter _ le_rfl]
  funext t
  simp only [G, unaryG, List.drop_length, List.take_length]
  by_cases hc : t = cnt
  · subst hc; simp [h8, h5.symm, hcnt]
  · by_cases hr : t = rem
    · subst hr; simp [hc, h6, hrem]
    · by_cases hd' : t = dst
      · subst hd'; simp [hc, hr]
      · simp [hc, hr, hd']

theorem bitsVal_take_mono {S : List Bool} : ∀ {j j' : ℕ}, j ≤ j' → j' ≤ S.length →
    bitsVal (S.take j) ≤ bitsVal (S.take j') := by
  intro j j' hjj' hj'
  induction j' with
  | zero => obtain rfl : j = 0 := by omega
            exact le_rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hjj' with h | h
    · rw [h]
    · have := ih (by omega) (by omega)
      rw [bitsVal_take_succ (by omega)]; omega

theorem sum_bitsVal_take_le {S : List Bool} : ∀ n ≤ S.length,
    ∑ j ∈ Finset.range n, bitsVal (S.take j) ≤ bitsVal (S.take n) := by
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, bitsVal_take_succ (by omega)]
    have := ih (by omega); omega

theorem iter_inner (htd : tmp ≠ dst) (X : Store k) (w : List Bool) (d : ℕ) : ∀ i : ℕ,
    (roundStep tmp (.prim (.snoc dst true)))^[i]
        (Function.update (Function.update X dst (List.replicate d true)) tmp w) =
      Function.update (Function.update X dst (List.replicate (d + i) true)) tmp (w.drop i) := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    funext t
    simp only [roundStep, tailAt, run_prim, Prim.apply]
    by_cases h : t = dst
    · subst h
      simp [Function.update_of_ne htd.symm]
      rw [← Nat.add_assoc, List.replicate_succ']
    · by_cases h' : t = tmp
      · subst h'; simp [h, List.tail_drop]
      · simp [h, h']

/-- The time of one doubling round, with every sweep charged `M`. -/
theorem cnt_unaryBody_le (M : ℕ) (Z : Store k) :
    ComponentMachines.cnt M (unaryBody rem dst tmp) Z ≤ 6 * M + 14 + (Z dst).length * (4 * M + 9) := by
  have hl : (run (.prim (.copy tmp dst)) Z) tmp = Z dst := by
    simp [run_prim, Prim.apply]
  simp only [unaryBody, ComponentMachines.cnt, hl, Prim.pad, Finset.sum_const, Finset.card_range,
    smul_eq_mul]
  split_ifs <;> nlinarith

/-- Every intermediate word of `unaryB` is at most `M` long, for `M` at least the longest word at
the start and the value of `src`. -/
theorem maxLe_unaryB (h1 : src ≠ rem) (h2 : src ≠ cnt) (h3 : src ≠ dst) (h4 : src ≠ tmp)
    (h5 : rem ≠ cnt) (h6 : rem ≠ dst) (h7 : rem ≠ tmp) (h8 : cnt ≠ dst) (h9 : cnt ≠ tmp)
    (h10 : dst ≠ tmp) (s : Store k) (hrem : s rem = []) (hcnt : s cnt = []) (hdst : s dst = [])
    (htmp : s tmp = []) {M : ℕ} (hM : maxLen s ≤ M) (hv : bitsVal (s src) ≤ M) :
    MaxLe M (unaryB src rem cnt dst tmp) s := by
  have hiter := iter_unaryB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 s hrem hcnt hdst htmp
  have hS : (s src).length ≤ M := (length_le_maxLen s src).trans hM
  set S := s src with hSdef
  have hvj : ∀ j ≤ S.length, bitsVal (S.take j) ≤ M := fun j hj =>
    (bitsVal_take_mono hj le_rfl).trans (by rw [List.take_length]; exact hv)
  have hG : ∀ j ≤ S.length, maxLen (unaryG s rem dst S j) ≤ M := fun j hj =>
    maxLen_update_le _ _ _ (maxLen_update_le _ _ _ hM (by simp; omega))
      (by simpa using hvj j hj)
  have hstart : run (.seq (.prim (.copy rem src)) (.prim (.copy cnt src))) s =
      Function.update (unaryG s rem dst S 0) cnt S := by
    funext t
    simp only [run_seq, run_prim, Prim.apply, unaryG, List.drop_zero, List.take_zero]
    by_cases hc : t = cnt
    · subst hc; simp only [Function.update_self]; exact (Function.update_of_ne h1 _ _).trans rfl
    · by_cases hr : t = rem
      · subst hr; simp [hc, h1.symm, h6] <;> rfl
      · by_cases hd' : t = dst
        · subst hd'; simp [hc, hr, hdst, bitsVal]
        · simp [hc, hr, hd']
  refine ⟨hM, maxLen_update_le _ _ _ hM hS, ?_⟩
  show MaxLe M (.loop cnt (unaryBody rem dst tmp))
    (run (.seq (.prim (.copy rem src)) (.prim (.copy cnt src))) s)
  rw [hstart]
  intro j hj
  rw [Function.update_self] at hj
  rw [hiter j hj.le]
  refine ⟨maxLen_update_le _ _ _ (hG j hj.le) (by simp; omega), ?_⟩
  rw [tailAt, Function.update_self, Function.update_idem]
  set w := (S.drop j).tail
  have hw : w.length ≤ M := by simp only [w, List.length_tail, List.length_drop]; omega
  set X := Function.update (unaryG s rem dst S j) cnt w with hX
  have hXM : maxLen X ≤ M := maxLen_update_le _ _ _ (hG j hj.le) hw
  have hv1 := bitsVal_take_succ hj
  have hvj1 := hvj (j + 1) hj
  set v := bitsVal (S.take j)
  have e1 : run (.prim (.copy tmp dst)) X = Function.update (Function.update X dst
      (List.replicate v true)) tmp (List.replicate v true) := by
    funext t
    simp only [run_prim, Prim.apply, X, unaryG]
    by_cases ht : t = tmp
    · subst ht; simp [h10.symm, h8.symm, v]
    · by_cases hd : t = dst
      · subst hd; simp [ht, h8.symm, v]
      · simp [ht, hd]
  refine ⟨hXM, ?_, ?_⟩
  · rw [e1]
    intro i hi
    rw [Function.update_self, List.length_replicate] at hi
    rw [iter_inner h10.symm]
    have hm : maxLen (Function.update (Function.update X dst (List.replicate (v + i) true)) tmp
        ((List.replicate v true).drop i)) ≤ M :=
      maxLen_update_le _ _ _ (maxLen_update_le _ _ _ hXM (by simp; omega)) (by simp; omega)
    exact ⟨hm, (maxLen_tailAt _ _).trans hm⟩
  · have e2 : run (.loop tmp (.prim (.snoc dst true))) (run (.prim (.copy tmp dst)) X) =
        Function.update (Function.update X dst (List.replicate (v + v) true)) tmp [] := by
      rw [e1, run_inner h10.symm, List.length_replicate]
    rw [e2]
    have hW : maxLen (Function.update (Function.update X dst (List.replicate (v + v) true))
        tmp []) ≤ M := maxLen_update_le _ _ _ (maxLen_update_le _ _ _ hXM (by simp; omega))
          (by simp)
    have hrem' : (Function.update (Function.update X dst (List.replicate (v + v) true)) tmp [])
        rem = S.drop j := by simp [X, unaryG, h7, h6, h5]
    refine ⟨?_, ?_⟩
    · show (if _ then _ else _)
      split_ifs <;> exact hW
    · show maxLen (run (.ifBit rem _ _) _) ≤ M
      rw [run_ifBit, hrem']
      split_ifs with hb
      · rw [hb] at hv1
        refine maxLen_update_le _ _ _ hW ?_
        simp [run_prim, Prim.apply, h10]
        simp at hv1; omega
      · exact (maxLen_update_le _ _ _ hW (by simp [run_prim, Prim.apply])).trans le_rfl

/-- The time of `unaryB` with every sweep charged `M`. -/
theorem cnt_unaryB_le (h1 : src ≠ rem) (h2 : src ≠ cnt) (h3 : src ≠ dst) (h4 : src ≠ tmp)
    (h5 : rem ≠ cnt) (h6 : rem ≠ dst) (h7 : rem ≠ tmp) (h8 : cnt ≠ dst) (h9 : cnt ≠ tmp)
    (h10 : dst ≠ tmp) (s : Store k) (hrem : s rem = []) (hcnt : s cnt = []) (hdst : s dst = [])
    (htmp : s tmp = []) (M : ℕ) :
    ComponentMachines.cnt M (unaryB src rem cnt dst tmp) s ≤
      20 * ((s src).length + bitsVal (s src) + 1) * (M + 1) := by
  have hiter := iter_unaryB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 s hrem hcnt hdst htmp
  set S := s src with hSdef
  have hstart : run (.seq (.prim (.copy rem src)) (.prim (.copy cnt src))) s =
      Function.update (unaryG s rem dst S 0) cnt S := by
    funext t
    simp only [run_seq, run_prim, Prim.apply, unaryG, List.drop_zero, List.take_zero]
    by_cases hc : t = cnt
    · subst hc; simp only [Function.update_self]; exact (Function.update_of_ne h1 _ _).trans rfl
    · by_cases hr : t = rem
      · subst hr; simp [hc, h1.symm, h6] <;> rfl
      · by_cases hd' : t = dst
        · subst hd'; simp [hc, hr, hdst, bitsVal]
        · simp [hc, hr, hd']
  have e : ComponentMachines.cnt M (unaryB src rem cnt dst tmp) s = (2 * M + 3) + ((2 * M + 3) +
      ComponentMachines.cnt M (.loop cnt (unaryBody rem dst tmp))
        (Function.update (unaryG s rem dst S 0) cnt S)) := by
    rw [← hstart]; simp [unaryB, ComponentMachines.cnt, Prim.pad, run_seq]
  rw [e]
  have hloop : ComponentMachines.cnt M (.loop cnt (unaryBody rem dst tmp))
      (Function.update (unaryG s rem dst S 0) cnt S) ≤
      2 + S.length * (8 * M + 18) + bitsVal S * (4 * M + 9) := by
    simp only [ComponentMachines.cnt, Function.update_self]
    split_ifs
    · omega
    · have hterm : ∀ j ∈ Finset.range S.length,
          2 * M + 3 + ComponentMachines.cnt M (unaryBody rem dst tmp) (tailAt cnt
            ((roundStep cnt (unaryBody rem dst tmp))^[j]
              (Function.update (unaryG s rem dst S 0) cnt S))) + 1 ≤
          (8 * M + 18) + bitsVal (S.take j) * (4 * M + 9) := by
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have := cnt_unaryBody_le (rem := rem) (dst := dst) (tmp := tmp) M (tailAt cnt
            ((roundStep cnt (unaryBody rem dst tmp))^[j]
              (Function.update (unaryG s rem dst S 0) cnt S)))
        rw [hiter j hj'.le] at this ⊢
        have hd : (tailAt cnt (Function.update (unaryG s rem dst S j) cnt (S.drop j))) dst =
            List.replicate (bitsVal (S.take j)) true := by
          simp [tailAt, unaryG, h8.symm]
        rw [hd, List.length_replicate] at this
        omega
      have hs := Finset.sum_le_sum hterm
      have hr : ∑ j ∈ Finset.range S.length, ((8 * M + 18) + bitsVal (S.take j) * (4 * M + 9)) =
          S.length * (8 * M + 18) +
            (∑ j ∈ Finset.range S.length, bitsVal (S.take j)) * (4 * M + 9) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          Finset.sum_mul]
      have hsum := sum_bitsVal_take_le (S := S) S.length le_rfl
      rw [List.take_length] at hsum
      have := Nat.mul_le_mul_right (4 * M + 9) hsum
      linarith
  nlinarith [hloop]

end

end SigabaNeo.ComponentMachines
