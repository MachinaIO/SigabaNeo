import PE.ExpLUT.Impl.TableTimeGen

/-!
# The time of the main phase of the `TableParse` machine

The main phase `mainRest` (the layers, the output layer, the verdict) on the store after the
prelude. Its loops count the templates (`1^(A+1)`, `1^A`, `1^C`, `1^(P-C)`, `1^(2^b)`, `1^t`),
which it never writes (`Tm`), and the words `r` (`A + 1` bits) and `E` (`b` bits). Every round is
charged between `2 maxLen + 4` and a constant times `maxLen`, and the longest word stays between
`Bm / 8` and `2 Bm`, so the time is `Θ(Rm · Bm)` (`time_mainRest_le`, `time_mainRest_ge`).
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTWords SigabaNeo.ComponentMachines.ExpLUTTable
open scoped Prog

namespace TableTM

/-! ### Lengths kept -/

/-- `p` keeps the length of tape `c`. -/
def LK (c : Fin 48) (p : Prog 48) : Prop := ∀ s : Tape.Store 48, (run p s c).length = (s c).length

theorem lk_of_lkB {c : Fin 48} {p : Prog 48} (hc : p.CoinFree) (h : lkB c p = true) : LK c p :=
  len_run_lk p hc h

theorem lk_seq {c : Fin 48} {p q : Prog 48} (hp : LK c p) (hq : LK c q) : LK c (p ⨾ q) :=
  fun s => by rw [run_seq, hq, hp]

theorem lk_loop {c i : Fin 48} {body : Prog 48} (hi : i ≠ c) (hb : LK c body) :
    LK c (.loop i body) := fun s => by
  rw [run_loop]
  generalize (s i).length = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', hb, Tape.tailAt, Function.update_of_ne (Ne.symm hi), ih]

theorem lk_forN {c ct t : Fin 48} {body : Prog 48} (hi : ct ≠ c) (hb : LK c body) :
    LK c (forN ct t body) := fun s => by
  rw [forN, run_seq, lk_loop hi hb, run_copy, Function.update_of_ne (Ne.symm hi)]

theorem lk_condSub {t q c : Fin 48} (htc : t ≠ c) : LK t (condSub t q c) := fun s => by
  simp only [condSub, sub, run_seq, run_prim, Prim.apply, run_ifBit]
  split_ifs <;> simp [Function.update_apply, htc]

/-! ### The templates -/

/-- The template tapes. -/
def tmT : List (Fin 48) := [7, 8, 9, 12, 13, 14, 15, 16]

/-- The lengths of the templates. -/
structure Tm (S b T : ℕ) (s : Tape.Store 48) : Prop where
  h7 : (s 7).length = aw S + 1
  h8 : (s 8).length = aw S
  h9 : (s 9).length = aw S + 1
  h12 : (s 12).length = 256 * S
  h13 : (s 13).length = 2 ^ aw S - 256 * S
  h14 : (s 14).length = 2 ^ b
  h15 : (s 15).length = T - 1
  h16 : (s 16).length = b

theorem tm_of_eq {S b T : ℕ} {s s' : Tape.Store 48} (h : ∀ i ∈ tmT, s' i = s i) (hs : Tm S b T s) :
    Tm S b T s' := by
  simp only [tmT, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨e7, e8, e9, e12, e13, e14, e15, e16⟩ := h
  exact ⟨by rw [e7, hs.h7], by rw [e8, hs.h8], by rw [e9, hs.h9], by rw [e12, hs.h12],
    by rw [e13, hs.h13], by rw [e14, hs.h14], by rw [e15, hs.h15], by rw [e16, hs.h16]⟩

theorem tm_run {S b T : ℕ} (p : Prog 48) (hc : p.CoinFree) (hp : tmT.all p.preservesB = true)
    {s : Tape.Store 48} (hs : Tm S b T s) : Tm S b T (run p s) := by
  refine tm_of_eq (fun i hi => run_eq_of_preserves p hc (preserves_of_preservesB ?_) s) hs
  exact List.all_eq_true.mp hp i hi

theorem tm_update {S b T : ℕ} (i : Fin 48) (hi : tmT.all (· != i) = true) (w : List Bool)
    {s : Tape.Store 48} (hs : Tm S b T s) : Tm S b T (Function.update s i w) := by
  refine tm_of_eq (fun j hj => Function.update_of_ne ?_ _ _) hs
  have := List.all_eq_true.mp hi j hj
  simpa using this

theorem tm_tailAt {S b T : ℕ} (i : Fin 48) (hi : tmT.all (· != i) = true)
    {s : Tape.Store 48} (hs : Tm S b T s) : Tm S b T (tailAt i s) := tm_update i hi _ hs

/-- Proves `Tm` of the stores reached from a `Tm` store. -/
macro "tmt" : tactic =>
  `(tactic| repeat' (first | assumption | refine tm_run _ (by rfl) (by rfl) ?_ | refine tm_update _ (by rfl) _ ?_ | refine tm_tailAt _ (by rfl) ?_))

/-- The loop-free bounds. -/
macro "cntUt" : tactic => `(tactic| (simp only [cntU, rd, bitBody, checkV, fin, seqs, push, sin,
    pp, condCarry, condSub, sub, Prim.pad, cp, clr, tl, nop, Pm]; omega))

theorem cnt_lf (M : ℕ) (p : Prog 48) (hp : loopFreeB p = true) {R : ℕ} (h : cntU M p ≤ R)
    (s : Tape.Store 48) : cnt M p s ≤ R := (cnt_le_cntU M p hp s).trans h

section
variable {S b T : ℕ}

/-- The counter idiom over a template, from above. -/
theorem forN_le (M : ℕ) (c t : Fin 48) (body : Prog 48) (hc : tmT.all (· != c) = true)
    (hbc : body.CoinFree) (hbp : tmT.all body.preservesB = true) {s : Tape.Store 48}
    (hs : Tm S b T s) {R : ℕ} (hR : ∀ s, Tm S b T s → cnt M body s ≤ R) :
    cnt M (forN c t body) s ≤ (2 * M + 3) + (2 + (s t).length * (2 * M + 4 + R)) :=
  cnt_forN_le M c t body s (Tm S b T) (tm_update c hc _ hs)
    (fun _ h => tm_run body hbc hbp (tm_tailAt c hc h)) (fun _ h => hR _ (tm_tailAt c hc h))

/-- The counter idiom over a template, from below. -/
theorem forN_ge (M : ℕ) (c t : Fin 48) (body : Prog 48) (hc : tmT.all (· != c) = true)
    (hbc : body.CoinFree) (hbp : tmT.all body.preservesB = true) {s : Tape.Store 48}
    (hs : Tm S b T s) {R : ℕ} (hR : ∀ s, Tm S b T s → R ≤ cnt M body s) :
    (s t).length * (2 * M + 4 + R) ≤ cnt M (forN c t body) s :=
  cnt_forN_ge M c t body s (Tm S b T) (tm_update c hc _ hs)
    (fun _ h => tm_run body hbc hbp (tm_tailAt c hc h)) (fun _ h => hR _ (tm_tailAt c hc h))

/-- A move of `n` bits. -/
theorem moveBits_le (M : ℕ) (r x c : Fin 48) (s : Tape.Store 48) :
    cnt M (moveBits r x c) s ≤ (2 * M + 3) + (2 + (s x).length * (2 * M + 4 + (4 * M + 7))) :=
  cnt_forN_le M c x (push r x ⨾ tl x) s (fun _ => True) trivial (fun _ _ => trivial)
    (fun _ _ => cnt_lf M _ rfl (by simp only [cntU, push, sin, tl, Prim.pad]; omega) _)

theorem moveBits_ge (M : ℕ) (r x c : Fin 48) (s : Tape.Store 48) :
    (s x).length * (2 * M + 4) ≤ cnt M (moveBits r x c) s := by
  show _ ≤ cnt M (forN c x (push r x ⨾ tl x)) s
  have := cnt_forN_ge M c x (push r x ⨾ tl x) s (fun _ => True) trivial (fun _ _ => trivial)
    (R := 0) (fun _ _ => Nat.zero_le _)
  simpa using this

theorem cnt_cp (M : ℕ) (i j : Fin 48) (s : Tape.Store 48) : cnt M (cp i j) s = 2 * M + 3 := by
  simp [cnt, Prim.pad]

theorem cnt_clr (M : ℕ) (i : Fin 48) (s : Tape.Store 48) : cnt M (clr i) s = 2 * M + 3 := by
  simp [cnt, Prim.pad]

/-! ### The blocks -/

theorem blockRead_le (M : ℕ) {s : Tape.Store 48} (hs : Tm S b T s) :
    cnt M blockRead s ≤ (aw S + 1) * (52 * M + 90) := by
  simp only [blockRead, seqs, cnt.eq_3, cnt_cp]
  have h := forN_le M 44 8 bitBody rfl rfl rfl (s := run (cp 37 10) (run (cp 36 9) s))
    (show Tm S b T _ by tmt) (R := 50 * M + 80) (fun _ _ => cnt_lf M _ rfl (by cntUt) _)
  have h8 : (run (cp 37 10) (run (cp 36 9) s) 8).length = aw S := (by tmt : Tm S b T _).h8
  rw [h8] at h
  nlinarith [Nat.zero_le (aw S * M), Nat.zero_le (aw S), Nat.zero_le M]

theorem divide_le (M : ℕ) {s : Tape.Store 48} (hs : Tm S b T s) :
    cnt M divide s ≤ (aw S + 1) * (28 * M + 46) := by
  simp only [divide, seqs, cnt.eq_3, cnt_cp]
  have h := forN_le M 44 7 ((push 38 39 ⨾ tl 39 ⨾ condSub 38 11 41 : Prog 48)) rfl rfl rfl
    (s := run (cp 39 36) (run (cp 38 9) s)) (show Tm S b T _ by tmt) (R := 20 * M + 30)
    (fun _ _ => cnt_lf M _ rfl (by cntUt) _)
  have h7 : (run (cp 39 36) (run (cp 38 9) s) 7).length = aw S + 1 := (by tmt : Tm S b T _).h7
  rw [h7] at h
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left h _) _) ?_
  nlinarith [Nat.zero_le (aw S * M), Nat.zero_le (aw S), Nat.zero_le M]

theorem lk_divBody : LK 38 ((push 38 39 ⨾ tl 39 ⨾ condSub 38 11 41 : Prog 48) : Prog 48) :=
  lk_seq (lk_of_lkB rfl rfl) (lk_seq (lk_of_lkB rfl rfl) (lk_condSub (by decide)))

theorem len_divide (s : Tape.Store 48) : (run divide s 38).length = (s 9).length := by
  simp only [divide, seqs, run_seq]
  rw [lk_forN (by decide) lk_divBody]
  simp [run_copy, Function.update_apply]

theorem len_canon38 {s : Tape.Store 48} (hs : Tm S b T s) :
    (run checkV (run divide (run blockRead s)) 38).length = aw S + 1 := by
  rw [run_eq_of_preserves checkV rfl (preserves_of_preservesB rfl), len_divide]
  exact (by tmt : Tm S b T _).h9

theorem canonBody_le (M : ℕ) {s : Tape.Store 48} (hs : Tm S b T s) :
    cnt M canonBody s ≤ (aw S + 1) * (100 * M + 170) := by
  simp only [canonBody, seqs, cnt.eq_3, cnt_clr]
  have h1 := blockRead_le M hs
  have h2 := divide_le M (s := run blockRead s) (show Tm S b T _ by tmt)
  have h3 := cnt_lf M checkV rfl (R := 6 * M + 9) (by cntUt) (run divide (run blockRead s))
  have h4 := moveBits_le M 34 38 45 (run checkV (run divide (run blockRead s)))
  rw [len_canon38 hs] at h4
  nlinarith [Nat.zero_le (aw S * M), Nat.zero_le (aw S), Nat.zero_le M]

theorem canonBody_ge (M : ℕ) {s : Tape.Store 48} (hs : Tm S b T s) :
    (aw S + 1) * (2 * M + 4) ≤ cnt M canonBody s := by
  simp only [canonBody, seqs, cnt.eq_3, cnt_clr]
  have h4 := moveBits_ge M 34 38 45 (run checkV (run divide (run blockRead s)))
  rw [len_canon38 hs] at h4
  omega

theorem chunk_le (M : ℕ) (reg : Fin 48) (hr : tmT.all (· != reg) = true)
    {s : Tape.Store 48} (hs : Tm S b T s) :
    cnt M (chunk reg) s ≤ (aw S + 1) * (14 * M + 24) := by
  have h := forN_le M 44 7 (seqs (pp 35 30) [push reg 30, clr 30]) rfl rfl
    (by revert hr; decide +revert) hs (R := 10 * M + 15)
    (fun _ _ => cnt_lf M _ rfl (by cntUt) _)
  rw [hs.h7] at h
  unfold chunk
  nlinarith [Nat.zero_le (aw S * M), Nat.zero_le (aw S), Nat.zero_le M]

theorem chunk_ge (M : ℕ) (reg : Fin 48) (hr : tmT.all (· != reg) = true)
    {s : Tape.Store 48} (hs : Tm S b T s) :
    (aw S + 1) * (2 * M + 4) ≤ cnt M (chunk reg) s := by
  have h := forN_ge M 44 7 (seqs (pp 35 30) [push reg 30, clr 30]) rfl rfl
    (by revert hr; decide +revert) hs (R := 0) (fun _ _ => Nat.zero_le _)
  rw [hs.h7] at h
  unfold chunk
  simpa using h

theorem padBody_le (M : ℕ) {s : Tape.Store 48} (hs : Tm S b T s) :
    cnt M padBody s ≤ (aw S + 1) * (80 * M + 140) := by
  simp only [padBody, seqs, cnt.eq_3, cnt_clr, cnt_cp]
  have h1 := blockRead_le M hs
  have h2 := chunk_le M 38 rfl (s := run (cp 38 9) (run blockRead s)) (show Tm S b T _ by tmt)
  have h3 := cnt_lf M checkV rfl (R := 6 * M + 9) (by cntUt)
    (run (chunk 38) (run (cp 38 9) (run blockRead s)))
  nlinarith [Nat.zero_le (aw S * M), Nat.zero_le (aw S), Nat.zero_le M]

theorem padBody_ge (M : ℕ) {s : Tape.Store 48} (hs : Tm S b T s) :
    (aw S + 1) * (2 * M + 4) ≤ cnt M padBody s := by
  simp only [padBody, seqs, cnt.eq_3, cnt_clr, cnt_cp]
  have h2 := chunk_ge M 38 rfl (s := run (cp 38 9) (run blockRead s)) (show Tm S b T _ by tmt)
  omega

theorem len_emit40 {s : Tape.Store 48} (hs : Tm S b T s) :
    (run (chunk 40) (run (cp 40 16) (run (.ifBlank 35 (cp 35 34) (nop 35)) s)) 40).length = b := by
  rw [lk_of_lkB (c := 40) (p := chunk 40) rfl rfl, run_copy, Function.update_self]
  exact (show Tm S b T _ by tmt).h16

theorem emitBody_le (M : ℕ) {s : Tape.Store 48} (hs : Tm S b T s) :
    cnt M emitBody s ≤ (aw S + b + 1) * (20 * M + 40) := by
  simp only [emitBody, seqs, cnt.eq_3, cnt.eq_4, cnt_cp, nop, ite_self]
  have h2 := chunk_le M 40 rfl (s := run (cp 40 16) (run (.ifBlank 35 (cp 35 34) (nop 35)) s))
    (show Tm S b T _ by tmt)
  have h3 := moveBits_le M 33 40 45
    (run (chunk 40) (run (cp 40 16) (run (.ifBlank 35 (cp 35 34) (nop 35)) s)))
  rw [len_emit40 hs] at h3
  simp only [nop] at h2 h3
  nlinarith [Nat.zero_le (aw S * M), Nat.zero_le (aw S), Nat.zero_le M, Nat.zero_le (b * M)]

theorem emitBody_ge (M : ℕ) {s : Tape.Store 48} (hs : Tm S b T s) :
    (aw S + b + 1) * (2 * M + 4) ≤ cnt M emitBody s := by
  simp only [emitBody, seqs, cnt.eq_3, cnt.eq_4, cnt_cp, nop, ite_self]
  have h2 := chunk_ge M 40 rfl (s := run (cp 40 16) (run (.ifBlank 35 (cp 35 34) (nop 35)) s))
    (show Tm S b T _ by tmt)
  have h3 := moveBits_ge M 33 40 45
    (run (chunk 40) (run (cp 40 16) (run (.ifBlank 35 (cp 35 34) (nop 35)) s)))
  rw [len_emit40 hs] at h3
  simp only [nop] at h2 h3
  nlinarith

theorem len_out38 {s : Tape.Store 48} (hs : Tm S b T s) :
    (run (push 38 29) (run (cp 38 9) (run rd s)) 38).length = aw S + 1 := by
  rw [lk_of_lkB (c := 38) (p := push 38 29) rfl rfl, run_copy, Function.update_self]
  exact (show Tm S b T _ by tmt).h9

theorem outCanon_le (M : ℕ) {s : Tape.Store 48} (hs : Tm S b T s) :
    cnt M outCanon s ≤ (aw S + 1) * (100 * M + 170) := by
  simp only [outCanon, seqs, cnt.eq_3, cnt_cp]
  have h1 := cnt_lf M rd rfl (R := 40 * M + 60) (by cntUt) s
  have h2 := cnt_lf M (push 38 29) rfl (R := 2 * M + 4) (by cntUt) (run (cp 38 9) (run rd s))
  have h3 := moveBits_le M 34 38 45 (run (push 38 29) (run (cp 38 9) (run rd s)))
  rw [len_out38 hs] at h3
  nlinarith [Nat.zero_le (aw S * M), Nat.zero_le (aw S), Nat.zero_le M]

theorem outCanon_ge (M : ℕ) {s : Tape.Store 48} (hs : Tm S b T s) :
    (aw S + 1) * (2 * M + 4) ≤ cnt M outCanon s := by
  simp only [outCanon, seqs, cnt.eq_3, cnt_cp]
  have h3 := moveBits_ge M 34 38 45 (run (push 38 29) (run (cp 38 9) (run rd s)))
  rw [len_out38 hs] at h3
  omega

theorem outPad_le (M : ℕ) {s : Tape.Store 48} (hs : Tm S b T s) :
    cnt M outPad s ≤ (aw S + 1) * (80 * M + 140) := by
  simp only [outPad, seqs, cnt.eq_3, cnt_cp, cnt_clr]
  have h1 := cnt_lf M rd rfl (R := 40 * M + 60) (by cntUt) s
  have h2 := cnt_lf M (push 36 29) rfl (R := 2 * M + 4) (by cntUt) (run (cp 36 9) (run rd s))
  have h3 := chunk_le M 38 rfl (s := run (cp 38 9) (run (push 36 29) (run (cp 36 9) (run rd s))))
    (show Tm S b T _ by tmt)
  have h4 := cnt_lf M checkV rfl (R := 6 * M + 9) (by cntUt)
    (run (chunk 38) (run (cp 38 9) (run (push 36 29) (run (cp 36 9) (run rd s)))))
  nlinarith [Nat.zero_le (aw S * M), Nat.zero_le (aw S), Nat.zero_le M]

theorem outPad_ge (M : ℕ) {s : Tape.Store 48} (hs : Tm S b T s) :
    (aw S + 1) * (2 * M + 4) ≤ cnt M outPad s := by
  simp only [outPad, seqs, cnt.eq_3, cnt_cp, cnt_clr]
  have h3 := chunk_ge M 38 rfl (s := run (cp 38 9) (run (push 36 29) (run (cp 36 9) (run rd s))))
    (show Tm S b T _ by tmt)
  omega

/-! ### The layers -/

theorem arith_le (A C D P E b M x1 x3 x5 : ℕ) (hP : C + D = P)
    (h1 : x1 ≤ 2 * M + 3 + (2 + C * (2 * M + 4 + (A + 1) * (100 * M + 170))))
    (h3 : x3 ≤ 2 * M + 3 + (2 + D * (2 * M + 4 + (A + 1) * (80 * M + 140))))
    (h5 : x5 ≤ 2 * M + 3 + (2 + E * (2 * M + 4 + (A + b + 1) * (20 * M + 40)))) :
    x1 + (2 * M + 3 + (x3 + (2 * M + 3 + x5))) ≤
      (P * (A + 1) + E * (A + b + 1) + 1) * (110 * M + 200) := by
  have e1 : C * (2 * M + 4 + (A + 1) * (100 * M + 170)) ≤ C * ((A + 1) * (110 * M + 200)) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have e3 : D * (2 * M + 4 + (A + 1) * (80 * M + 140)) ≤ D * ((A + 1) * (110 * M + 200)) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have e5 : E * (2 * M + 4 + (A + b + 1) * (20 * M + 40)) ≤ E * ((A + b + 1) * (110 * M + 200)) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have e : (P * (A + 1) + E * (A + b + 1) + 1) * (110 * M + 200) =
      C * ((A + 1) * (110 * M + 200)) + D * ((A + 1) * (110 * M + 200)) +
        E * ((A + b + 1) * (110 * M + 200)) + (110 * M + 200) := by subst hP; ring
  omega

theorem arith_ge (A C D P E b M x1 x3 x5 : ℕ) (hP : C + D = P)
    (h1 : C * (2 * M + 4 + (A + 1) * (2 * M + 4)) ≤ x1)
    (h3 : D * (2 * M + 4 + (A + 1) * (2 * M + 4)) ≤ x3)
    (h5 : E * (2 * M + 4 + (A + b + 1) * (2 * M + 4)) ≤ x5) :
    (P * (A + 1) + E * (A + b + 1)) * (2 * M + 4) ≤ x1 + (2 * M + 3 + (x3 + (2 * M + 3 + x5))) := by
  have e1 : C * ((A + 1) * (2 * M + 4)) ≤ C * (2 * M + 4 + (A + 1) * (2 * M + 4)) :=
    Nat.mul_le_mul_left _ (by omega)
  have e3 : D * ((A + 1) * (2 * M + 4)) ≤ D * (2 * M + 4 + (A + 1) * (2 * M + 4)) :=
    Nat.mul_le_mul_left _ (by omega)
  have e5 : E * ((A + b + 1) * (2 * M + 4)) ≤ E * (2 * M + 4 + (A + b + 1) * (2 * M + 4)) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : (P * (A + 1) + E * (A + b + 1)) * (2 * M + 4) =
      C * ((A + 1) * (2 * M + 4)) + D * ((A + 1) * (2 * M + 4)) +
        E * ((A + b + 1) * (2 * M + 4)) := by subst hP; ring
  omega

theorem CD_eq (S : ℕ) : 256 * S + (2 ^ aw S - 256 * S) = 2 ^ aw S := by
  have := TableSpec.le_pow_tableAddress S
  simp only [aw]; omega

/-- The rounds of one layer, but the overhead: `P (A + 1) + 2^b (A + b + 1)`. -/
abbrev Qm (S b : ℕ) : ℕ := 2 ^ aw S * (aw S + 1) + 2 ^ b * (aw S + b + 1)

theorem layerBody_le (M : ℕ) {s : Tape.Store 48} (hs : Tm S b T s) :
    cnt M layerBody s ≤ (Qm S b + 1) * (110 * M + 200) := by
  simp only [layerBody, seqs, cnt.eq_3, cnt_cp, cnt_clr]
  have h1 := forN_le M 43 12 canonBody rfl rfl rfl hs (fun _ h => canonBody_le M h)
  have h3 := forN_le M 43 13 padBody rfl rfl rfl
    (s := run (cp 35 34) (run (forN 43 12 canonBody) s)) (show Tm S b T _ by tmt)
    (fun _ h => padBody_le M h)
  have h5 := forN_le M 43 14 emitBody rfl rfl rfl
    (s := run (clr 35) (run (forN 43 13 padBody) (run (cp 35 34) (run (forN 43 12 canonBody) s))))
    (show Tm S b T _ by tmt) (fun _ h => emitBody_le M h)
  rw [hs.h12] at h1
  rw [(show Tm S b T _ by tmt).h13] at h3
  rw [(show Tm S b T _ by tmt).h14] at h5
  exact arith_le _ _ _ _ _ _ _ _ _ _ (CD_eq S) h1 h3 h5

theorem layerBody_ge (M : ℕ) {s : Tape.Store 48} (hs : Tm S b T s) :
    Qm S b * (2 * M + 4) ≤ cnt M layerBody s := by
  simp only [layerBody, seqs, cnt.eq_3, cnt_cp, cnt_clr]
  have h1 := forN_ge M 43 12 canonBody rfl rfl rfl hs (fun _ h => canonBody_ge M h)
  have h3 := forN_ge M 43 13 padBody rfl rfl rfl
    (s := run (cp 35 34) (run (forN 43 12 canonBody) s)) (show Tm S b T _ by tmt)
    (fun _ h => padBody_ge M h)
  have h5 := forN_ge M 43 14 emitBody rfl rfl rfl
    (s := run (clr 35) (run (forN 43 13 padBody) (run (cp 35 34) (run (forN 43 12 canonBody) s))))
    (show Tm S b T _ by tmt) (fun _ h => emitBody_ge M h)
  rw [hs.h12] at h1
  rw [(show Tm S b T _ by tmt).h13] at h3
  rw [(show Tm S b T _ by tmt).h14] at h5
  exact arith_ge _ _ _ _ _ _ _ _ _ _ (CD_eq S) h1 h3 h5

theorem outLayer_le (M : ℕ) {s : Tape.Store 48} (hs : Tm S b T s) :
    cnt M outLayer s ≤ (Qm S b + 1) * (110 * M + 200) := by
  simp only [outLayer, seqs, cnt.eq_3, cnt_cp, cnt_clr]
  have h1 := forN_le M 43 12 outCanon rfl rfl rfl hs (fun _ h => outCanon_le M h)
  have h3 := forN_le M 43 13 outPad rfl rfl rfl
    (s := run (cp 35 34) (run (forN 43 12 outCanon) s)) (show Tm S b T _ by tmt)
    (fun _ h => outPad_le M h)
  have h5 := forN_le M 43 14 emitBody rfl rfl rfl
    (s := run (clr 35) (run (forN 43 13 outPad) (run (cp 35 34) (run (forN 43 12 outCanon) s))))
    (show Tm S b T _ by tmt) (fun _ h => emitBody_le M h)
  rw [hs.h12] at h1
  rw [(show Tm S b T _ by tmt).h13] at h3
  rw [(show Tm S b T _ by tmt).h14] at h5
  exact arith_le _ _ _ _ _ _ _ _ _ _ (CD_eq S) h1 h3 h5

theorem outLayer_ge (M : ℕ) {s : Tape.Store 48} (hs : Tm S b T s) :
    Qm S b * (2 * M + 4) ≤ cnt M outLayer s := by
  simp only [outLayer, seqs, cnt.eq_3, cnt_cp, cnt_clr]
  have h1 := forN_ge M 43 12 outCanon rfl rfl rfl hs (fun _ h => outCanon_ge M h)
  have h3 := forN_ge M 43 13 outPad rfl rfl rfl
    (s := run (cp 35 34) (run (forN 43 12 outCanon) s)) (show Tm S b T _ by tmt)
    (fun _ h => outPad_ge M h)
  have h5 := forN_ge M 43 14 emitBody rfl rfl rfl
    (s := run (clr 35) (run (forN 43 13 outPad) (run (cp 35 34) (run (forN 43 12 outCanon) s))))
    (show Tm S b T _ by tmt) (fun _ h => emitBody_ge M h)
  rw [hs.h12] at h1
  rw [(show Tm S b T _ by tmt).h13] at h3
  rw [(show Tm S b T _ by tmt).h14] at h5
  exact arith_ge _ _ _ _ _ _ _ _ _ _ (CD_eq S) h1 h3 h5

theorem mainRest_le (M : ℕ) {s : Tape.Store 48} (hs : Tm S b T s) (hT : 1 ≤ T) :
    cnt M mainRest s ≤ T * (Qm S b + 1) * (220 * M + 400) := by
  simp only [mainRest, seqs, cnt.eq_3]
  have h1 : cnt M layers s ≤ _ :=
    forN_le M 42 15 layerBody rfl rfl rfl hs (fun _ h => layerBody_le M h)
  have h2 := outLayer_le M (s := run layers s) (show Tm S b T _ by tmt)
  have h3 := cnt_lf M fin rfl (R := 20 * M + 30) (by cntUt) (run outLayer (run layers s))
  rw [hs.h15] at h1
  generalize Qm S b = Q at *
  have e1 : (T - 1) * (2 * M + 4 + (Q + 1) * (110 * M + 200)) ≤
      (T - 1) * ((Q + 1) * (220 * M + 400)) :=
    Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (Q * M)])
  have e : T * (Q + 1) * (220 * M + 400) =
      (T - 1) * ((Q + 1) * (220 * M + 400)) + (Q + 1) * (220 * M + 400) := by
    obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have e2 : (Q + 1) * (220 * M + 400) = 2 * ((Q + 1) * (110 * M + 200)) := by ring
  have e3 : 110 * M + 200 ≤ (Q + 1) * (110 * M + 200) := by nlinarith [Nat.zero_le (Q * M)]
  omega

theorem mainRest_ge (M : ℕ) {s : Tape.Store 48} (hs : Tm S b T s) (hT : 1 ≤ T) :
    T * (Qm S b + 1) * (M + 2) ≤ cnt M mainRest s := by
  simp only [mainRest, seqs, cnt.eq_3]
  have h1 : _ ≤ cnt M layers s :=
    forN_ge M 42 15 layerBody rfl rfl rfl hs (fun _ h => layerBody_ge M h)
  have h2 := outLayer_ge M (s := run layers s) (show Tm S b T _ by tmt)
  rw [hs.h15] at h1
  have hQ : 1 ≤ Qm S b := by
    have : 1 ≤ 2 ^ aw S := Nat.one_le_two_pow
    have : 1 ≤ 2 ^ aw S * (aw S + 1) := Nat.mul_pos (by omega) (by omega)
    simp only [Qm]; omega
  generalize Qm S b = Q at *
  have e : T * (Q + 1) * (M + 2) * 2 =
      (T - 1) * (2 * M + 4 + Q * (2 * M + 4)) + (Q + 1) * (2 * M + 4) := by
    obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have e2 : (Q + 1) * (2 * M + 4) ≤ 2 * (Q * (2 * M + 4)) := by nlinarith
  omega

end

/-! ### On the store after the prelude -/

theorem maxLen_run_f1L {M : ℕ} (hM : 1 ≤ M) : ∀ (p : Prog 48), f1L p = true →
    ∀ s : Tape.Store 48, maxLen s ≤ M → maxLen (run p s) ≤ M + 1
  | .prim p, _, s, hs => by
    rw [run_prim]
    have h := Prim.maxLen_apply p s hs
    have : p.grow ≤ 1 := by cases p <;> simp [Prim.grow]
    omega
  | .seq p q, h, s, hs => by
    simp only [f1L, Bool.and_eq_true] at h
    rw [run_seq]; exact maxLen_run_f1L hM q h.2 _ (maxLen_run_f1 hM p h.1 s hs)
  | .coin _, h, s, hs => (maxLen_run_f1 hM _ h s hs).trans (Nat.le_succ _)
  | .ifBlank _ _ _, h, s, hs => (maxLen_run_f1 hM _ h s hs).trans (Nat.le_succ _)
  | .ifBit _ _ _, h, s, hs => (maxLen_run_f1 hM _ h s hs).trans (Nat.le_succ _)
  | .loop _ _, h, s, hs => (maxLen_run_f1 hM _ h s hs).trans (Nat.le_succ _)

section
variable {S b T M Wl : ℕ} {W : List Bool} {l : ℕ}

theorem tm_G0 : Tm S b T (G (c0 S b T M Wl W l) (m0 S b T Wl W l)) where
  h7 := by simp [G_apply, Gl, c0]
  h8 := by simp [G_apply, Gl, c0]
  h9 := by simp [G_apply, Gl, c0]
  h12 := by simp [G_apply, Gl, c0]
  h13 := by simp [G_apply, Gl, c0]
  h14 := by simp [G_apply, Gl, c0]
  h15 := by simp [G_apply, Gl, c0]
  h16 := by simp [G_apply, Gl, c0]

theorem maxLen_G0 (hS : 0 < S) (hW : W.length = M) :
    maxLen (G (c0 S b T M Wl W l) (m0 S b T Wl W l)) ≤ 2 * Bm S b T M Wl := by
  have hA : 8 ≤ aw S := by rw [aw, TableSpec.tableAddress_eq S hS]; omega
  have hCP : 256 * S ≤ 2 ^ aw S := TableSpec.le_pow_tableAddress S
  have hP1 : 1 ≤ 2 ^ aw S := Nat.one_le_two_pow
  have hPA : 2 ^ aw S ≤ 2 ^ aw S * aw S := Nat.le_mul_of_pos_right _ (by omega)
  have hA1 : aw S ≤ 2 ^ aw S * aw S := Nat.le_mul_of_pos_left _ hP1
  have hR : 256 * S * (aw S + 1) ≤ 2 * (2 ^ aw S * aw S) := by
    have : 256 * S * (aw S + 1) ≤ 2 ^ aw S * (aw S + 1) := Nat.mul_le_mul_right _ hCP
    nlinarith
  have hb : b ≤ 2 ^ b := (Nat.lt_two_pow_self).le
  have sS := size_le_self S
  have sT := size_le_self T
  have sM := size_le_self M
  have sW := size_le_self Wl
  have hBm : Bm S b T M Wl = M + Wl + T + T * 2 ^ b * b + 2 ^ aw S * aw S + 2 ^ b + Nat.size S +
      Nat.size b + 1 := rfl
  refine maxLen_ofList_le ?_
  simp only [Gl, c0, m0, List.forall_mem_cons, List.length_nil, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, List.length_replicate, List.length_tail,
    List.length_append, List.length_singleton, List.length_cons, Component.length_bitsBE, hW]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩ <;> omega

theorem bm_pos : 1 ≤ Bm S b T M Wl := Nat.le_add_left 1 _

/-- **Upper bound** on the time of the main phase. -/
theorem time_mainRest_le (hS : 0 < S) (hT : 1 ≤ T) (hW : W.length = M) :
    exactTime mainRest (G (c0 S b T M Wl W l) (m0 S b T Wl W l)) ≤
      840 * (Rm S b T * Bm S b T M Wl) := by
  have hB := maxLen_G0 (b := b) (T := T) (Wl := Wl) (l := l) hS hW
  have hp0 := bm_pos (S := S) (b := b) (T := T) (M := M) (Wl := Wl)
  have h1 := exactTime_le_cnt mainRest _ (maxLe_of_f1L (by omega) mainRest rfl _ hB)
  have h2 := mainRest_le (2 * Bm S b T M Wl) (tm_G0 (S := S) (b := b) (M := M) (Wl := Wl) (W := W) (l := l)) hT
  have hR : Rm S b T = T * (Qm S b + 1) := rfl
  have hp := bm_pos (S := S) (b := b) (T := T) (M := M) (Wl := Wl)
  rw [hR]
  generalize T * (Qm S b + 1) = X at *
  generalize Bm S b T M Wl = B at *
  nlinarith

/-- The words after the main phase. -/
theorem maxLen_mainRest (hS : 0 < S) (hW : W.length = M) :
    maxLen (run mainRest (G (c0 S b T M Wl W l) (m0 S b T Wl W l))) ≤ 3 * Bm S b T M Wl := by
  have hB := maxLen_G0 (b := b) (T := T) (Wl := Wl) (l := l) hS hW
  have hp := bm_pos (S := S) (b := b) (T := T) (M := M) (Wl := Wl)
  have := maxLen_run_f1L (by omega) mainRest rfl _ hB
  omega

theorem lower_at (hT : 1 ≤ T) (c : Fin 48)
    (hc : MaxGe ((G (c0 S b T M Wl W l) (m0 S b T Wl W l)) c).length mainRest
      (G (c0 S b T M Wl W l) (m0 S b T Wl W l))) :
    Rm S b T * (((G (c0 S b T M Wl W l) (m0 S b T Wl W l)) c).length + 2) ≤
      exactTime mainRest (G (c0 S b T M Wl W l) (m0 S b T Wl W l)) :=
  (mainRest_ge _ (tm_G0 (S := S) (b := b)) hT).trans (cnt_le_exactTime _ _ hc)

/-- **Lower bound** on the time of the main phase. -/
theorem time_mainRest_ge (hS : 0 < S) (hT : 1 ≤ T) (hW : W.length = M) :
    Rm S b T * Bm S b T M Wl ≤ 10 * exactTime mainRest (G (c0 S b T M Wl W l) (m0 S b T Wl W l)) := by
  have p5 := lower_at (S := S) (b := b) (M := M) (Wl := Wl) (W := W) (l := l) hT 5
    (maxGe_of_preserves mainRest rfl (preserves_of_preservesB rfl) _)
  have p6 := lower_at (S := S) (b := b) (M := M) (Wl := Wl) (W := W) (l := l) hT 6
    (maxGe_of_preserves mainRest rfl (preserves_of_preservesB rfl) _)
  have p14 := lower_at (S := S) (b := b) (M := M) (Wl := Wl) (W := W) (l := l) hT 14
    (maxGe_of_preserves mainRest rfl (preserves_of_preservesB rfl) _)
  have p15 := lower_at (S := S) (b := b) (M := M) (Wl := Wl) (W := W) (l := l) hT 15
    (maxGe_of_preserves mainRest rfl (preserves_of_preservesB rfl) _)
  have p0 := lower_at (S := S) (b := b) (M := M) (Wl := Wl) (W := W) (l := l) hT 0
    (maxGe_of_preserves mainRest rfl (preserves_of_preservesB rfl) _)
  have p1 := lower_at (S := S) (b := b) (M := M) (Wl := Wl) (W := W) (l := l) hT 1
    (maxGe_of_preserves mainRest rfl (preserves_of_preservesB rfl) _)
  have p33 := lower_at (S := S) (b := b) (M := M) (Wl := Wl) (W := W) (l := l) hT 33
    (maxGe_of_lk mainRest rfl rfl _)
  have p34 := lower_at (S := S) (b := b) (M := M) (Wl := Wl) (W := W) (l := l) hT 34
    (maxGe_of_lk mainRest rfl rfl _)
  generalize exactTime mainRest (G (c0 S b T M Wl W l) (m0 S b T Wl W l)) = E at *
  simp only [G_apply, Gl, c0, m0, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
    List.getD_cons_succ, List.getD_cons_zero,
    List.length_replicate, Component.length_bitsBE, hW] at p5 p6 p14 p15 p0 p1 p33 p34
  have hP : 2 ^ aw S < 2 * (256 * S) := TableSpec.pow_tableAddress_lt S hS
  have hPA : 2 ^ aw S * aw S ≤ 2 * (256 * S * (aw S + 1)) := by
    have : 2 ^ aw S * aw S ≤ 2 * (256 * S) * aw S := Nat.mul_le_mul_right _ hP.le
    nlinarith
  have hBm : Bm S b T M Wl ≤ (M + 2) + (Wl + 2) + (2 ^ b + 2) + (T - 1 + 2) + (Nat.size S + 2) +
      (Nat.size b + 2) + (T * 2 ^ b * b + 2) + 2 * (256 * S * (aw S + 1) + 2) := by
    simp only [Bm]; omega
  have := Nat.mul_le_mul_left (Rm S b T) hBm
  nlinarith

end

end TableTM

end AdvancedCryptography.ExpLUT.Arch
