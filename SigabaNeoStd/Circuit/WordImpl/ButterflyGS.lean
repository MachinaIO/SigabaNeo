import SigabaNeoStd.Circuit.WordImpl.Basic

/-!
# `ButterflyGS` on column primitives

`ButterflyGS.columns`: `(a + b) mod q` and `(a + q - b) t mod q` in `Θ(w²)` steps, on nine tapes
(`0` the parameter `w`, then `u`; `1` `a`, then `v`; `2` `b`; `3` `t`; `4` `q`; `5` a copy of `a`,
then the difference; `6` the product; `7` scratch; `8` the counter): pad `a`, `b`, `q` to `w + 2`
bits and copy `a`, `addModB` (`a := a + b mod q`), `subModB` (`d := a + q - b mod q`), the Horner
block `mulModB` (`d t mod q` on tape `6`), then clear, unpad and move the outputs.

The time is a function of `w` because the program is oblivious; its lower bound is read off the
run on the admissible input `a = b = t = 0`, `q = 1`, which has the word lengths of every input.
-/

namespace SigabaNeo.Circuit.Word

open SigabaNeo.Tape SigabaNeo.Tape.Prog

/-- Clear the parameter, pad `a`, `b`, `q` and copy `a`. -/
def gsPre : Prog 9 :=
  seqs (prim (.clear 0)) [prim (.cons 1 false), prim (.cons 1 false), prim (.cons 2 false),
    prim (.cons 2 false), prim (.cons 4 false), prim (.cons 4 false), prim (.copy 5 1)]

/-- Clear `b`, `q` and the difference, unpad the outputs and move them to tapes `0` and `1`. -/
def gsPost : Prog 9 :=
  seqs (prim (.clear 2)) [prim (.clear 4), prim (.clear 5), prim (.tail 1), prim (.tail 1),
    prim (.copy 0 1), prim (.tail 6), prim (.tail 6), prim (.copy 1 6), prim (.clear 6)]

/-- `ButterflyGS` on nine tapes. -/
def gsP : Prog 9 :=
  seq gsPre (seq (addModB 1 2 4 7) (seq (subModB 5 2 4 7) (seq (mulModB 6 5 3 4 7 8) gsPost)))

theorem wf_gsP : gsP.WF :=
  ⟨wf_seqs (by trivial) (by prims_tac), wf_addModB _ _ _ _, wf_subModB _ _ _ _,
    wf_mulModB (by decide) (by decide) (by decide), wf_seqs (by trivial) (by prims_tac)⟩

theorem coinFree_gsP : gsP.CoinFree := rfl

theorem obl_gsP : gsP.Obl :=
  .seq (obl_seqs (.prim _) (by prims_tac))
    (.seq (obl_addModB _ _ _ _) (.seq (obl_subModB _ _ _ _) (.seq (obl_mulModB _ _ _ _ _ _)
      (obl_seqs (.prim _) (by prims_tac)))))

theorem run_gsPre (W A B T Q : List Bool) :
    run gsPre (ofList [W, A, B, T, Q]) =
      ofList [[], false :: false :: A, false :: false :: B, T, false :: false :: Q,
        false :: false :: A] := by
  funext i
  fin_cases i <;> simp [gsPre, run_prim, Prim.apply]

/-- The sum and the difference. -/
theorem run_gsFront (W T : List Bool) {w a b q : ℕ} (ha : a < q) (hb : b < q) (hq : q < 2 ^ w) :
    ∃ U D : List Bool, U.length = w + 2 ∧ D.length = w + 2 ∧ bitsVal U = (a + b) % q ∧
      bitsVal D = (a + q - b) % q ∧
      run (subModB 5 2 4 7) (run (addModB 1 2 4 7)
        (run gsPre (ofList [W, Component.bitsBE w a, Component.bitsBE w b, T, Component.bitsBE w q]))) =
        ofList [[], U, false :: false :: Component.bitsBE w b, T, false :: false :: Component.bitsBE w q, D] := by
  rw [run_gsPre]
  set A := false :: false :: Component.bitsBE w a
  set B := false :: false :: Component.bitsBE w b
  set Q := false :: false :: Component.bitsBE w q
  have hAv : bitsVal A = a := bitsVal_pad_bitsBE (ha.trans hq)
  have hBv : bitsVal B = b := bitsVal_pad_bitsBE (hb.trans hq)
  have hQv : bitsVal Q = q := bitsVal_pad_bitsBE hq
  obtain ⟨U, hUl, hUv, hrun⟩ := run_addModB (x := 1) (y := 2) (q := 4) (c := 7) (by decide)
    (by decide) (by decide) (ofList [[], A, B, T, Q, A] : Store 9) (n := w + 1)
    (by simp [A]) (by simp [B]) (by simp [Q]) (by simp [hQv, pow_succ]; omega)
    (by simp [hAv, hQv, ha]) (by simp [hBv, hQv, hb])
  have hs₂ : Function.update (Function.update (ofList [[], A, B, T, Q, A] : Store 9) 7 []) 1 U =
      ofList [[], U, B, T, Q, A] := by
    funext i; fin_cases i <;> simp
  rw [hrun, hs₂]
  obtain ⟨D, hDl, hDv, hrun'⟩ := run_subModB (x := 5) (y := 2) (q := 4) (c := 7) (by decide)
    (by decide) (by decide) (by decide) (ofList [[], U, B, T, Q, A] : Store 9) (n := w + 1)
    (by simp [A]) (by simp [B]) (by simp [Q]) (by simp [hQv, pow_succ]; omega)
    (by simp [hAv, hQv, ha]) (by simp [hBv, hQv, hb])
  have hs₃ : Function.update (Function.update (ofList [[], U, B, T, Q, A] : Store 9) 7 []) 5 D =
      ofList [[], U, B, T, Q, D] := by
    funext i; fin_cases i <;> simp
  rw [hrun', hs₃]
  simp only [ofList_apply, show ((1 : Fin 9) : ℕ) = 1 from rfl, show ((5 : Fin 9) : ℕ) = 5 from rfl,
    show ((2 : Fin 9) : ℕ) = 2 from rfl, show ((4 : Fin 9) : ℕ) = 4 from rfl,
    List.getD_cons_succ, List.getD_cons_zero, hAv, hBv, hQv] at hUv hDv
  exact ⟨U, D, hUl, hDl, hUv, hDv, rfl⟩

/-- **Correctness of the program.** -/
theorem run_gsP (W : List Bool) {w a b t q : ℕ} (ha : a < q) (hb : b < q) (ht : t < 2 ^ w)
    (hq : q < 2 ^ w) :
    run gsP (ofList [W, Component.bitsBE w a, Component.bitsBE w b, Component.bitsBE w t, Component.bitsBE w q]) =
      ofList [Component.bitsBE w ((a + b) % q), Component.bitsBE w ((a + q - b) * t % q)] := by
  obtain ⟨U, D, hUl, hDl, hUv, hDv, hfront⟩ := run_gsFront W (Component.bitsBE w t) ha hb hq
  rw [gsP, run_seq, run_seq, run_seq, hfront, run_seq]
  set B := false :: false :: Component.bitsBE w b
  set Q := false :: false :: Component.bitsBE w q
  have hQv : bitsVal Q = q := bitsVal_pad_bitsBE hq
  have hDq : bitsVal D < q := by rw [hDv]; exact Nat.mod_lt _ (by omega)
  obtain ⟨R, hRl, hRv, hrun⟩ := run_mulModB (r := 6) (a := 5) (b := 3) (q := 4) (c := 7) (n := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ofList [[], U, B, Component.bitsBE w t, Q, D] : Store 9) (m := w + 1)
    (by simpa using hDl) (by simp [Q]) (by simp [hQv, pow_succ]; omega)
    (by simpa [hQv] using hDq) (by simp) (by simp)
  have hs : Function.update (Function.update (ofList [[], U, B, Component.bitsBE w t, Q, D] : Store 9) 6 R)
      3 [] = ofList [[], U, B, [], Q, D, R] := by
    funext i; fin_cases i <;> simp
  rw [hrun, hs]
  have hpost : run gsPost (ofList [[], U, B, [], Q, D, R]) = ofList [U.tail.tail, R.tail.tail] := by
    funext i; fin_cases i <;> simp [gsPost, run_prim, Prim.apply]
  rw [hpost]
  simp only [ofList_apply, show ((3 : Fin 9) : ℕ) = 3 from rfl, show ((5 : Fin 9) : ℕ) = 5 from rfl,
    show ((4 : Fin 9) : ℕ) = 4 from rfl, List.getD_cons_succ, List.getD_cons_zero, hDv, hQv,
    bitsVal_bitsBE, Nat.mod_eq_of_lt ht, Nat.mod_mul_mod] at hRv
  have hU : bitsVal U < 2 ^ w := by rw [hUv]; exact (Nat.mod_lt _ (by omega)).trans hq
  have hR : bitsVal R < 2 ^ w := by rw [hRv]; exact (Nat.mod_lt _ (by omega)).trans hq
  rw [tail_tail_eq_bitsBE hUl hU, tail_tail_eq_bitsBE hRl hR, hUv, hRv]

/-! ### The implementation -/

theorem canonStore_gs (w : ℕ) :
    canonStore ButterflyGS 9 [w] =
      ofList [Component.bitsBE (Nat.size w) w, Component.bitsBE w 0, Component.bitsBE w 0, Component.bitsBE w 0,
        Component.bitsBE w 0] := by
  rw [canonStore, show ButterflyGS.zeroInputs [w] = [[0], [0], [0], [0]] by
    simp [Component.zeroInputs, ButterflyGS, residueComponent, port, Size.eval]]
  exact inputStore_residue4 9 w 0 0 0 0

theorem maxLen_canonStore_gs (w : ℕ) : maxLen (canonStore ButterflyGS 9 [w]) ≤ w := by
  rw [canonStore_gs]
  exact maxLen_ofList_le (by simp [size_le_self])

theorem exactTime_gsP_bounds (w : ℕ) :
    w * (2 * w + 8) ≤ exactTime gsP (canonStore ButterflyGS 9 [w]) ∧
      exactTime gsP (canonStore ButterflyGS 9 [w]) ≤ 300 * (w + 5) ^ 2 := by
  constructor
  · rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp
    -- the run on `a = b = t = 0`, `q = 1` has the word lengths of the zero inputs
    have hq : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
    set s₁ : Store 9 := ofList [Component.bitsBE (Nat.size w) w, Component.bitsBE w 0, Component.bitsBE w 0,
      Component.bitsBE w 0, Component.bitsBE w 1] with hs₁
    have hs : SameLens (canonStore ButterflyGS 9 [w]) s₁ := by
      rw [canonStore_gs]; intro i; fin_cases i <;> simp [s₁]
    rw [obl_gsP.exactTime_eq hs]
    obtain ⟨U, D, -, hDl, -, -, hfront⟩ := run_gsFront (Component.bitsBE (Nat.size w) w) (Component.bitsBE w 0)
      (a := 0) (b := 0) (by omega) (by omega) hq
    have h := le_exactTime_mulModB (r := 6) (a := 5) (b := 3) (q := 4) (c := 7) (n := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (ofList [[], U, false :: false :: Component.bitsBE w 0, Component.bitsBE w 0,
        false :: false :: Component.bitsBE w 1, D] : Store 9)
    simp only [ofList_apply, show ((3 : Fin 9) : ℕ) = 3 from rfl,
      show ((5 : Fin 9) : ℕ) = 5 from rfl, List.getD_cons_succ, List.getD_cons_zero,
      Component.length_bitsBE, hDl] at h
    rw [← hfront, ← hs₁] at h
    rw [gsP, exactTime_seq, exactTime_seq, exactTime_seq, exactTime_seq]
    have : w * (2 * w + 8) = w * (2 * (w + 2) + 4) := by ring
    omega
  · refine (exactTime_le_timeBound gsP coinFree_gsP w _ (maxLen_canonStore_gs w)).trans ?_
    have hM := timeBound_mulModB_le (k := 9) 6 5 3 4 7 8 (lenBound gsPre w)
    simp only [gsP, gsPre, gsPost, seqs, timeBound, lenBound, Prim.pad, Prim.grow,
      lenBound_mulModB, lenBound_addModB, timeBound_addModB, lenBound_subModB, timeBound_subModB,
      add_zero] at hM ⊢
    nlinarith

/-- The machine of `ButterflyGS.columns`. -/
noncomputable abbrev ButterflyGS.columnsMachine : ComponentMachine := componentMachine (relay ButterflyGS gsP)

theorem ButterflyGS.columns_implements :
    ButterflyGS.columnsMachine.Implements ButterflyGS
      fun ps => exactTime (relay ButterflyGS gsP) (canonStore ButterflyGS 9 ps) :=
  implements_componentMachine ButterflyGS gsP wf_gsP coinFree_gsP obl_gsP
    (fun _ => rfl) (by decide) fun ps xs h => by
      obtain ⟨w, a, b, t, q, rfl, rfl, -, -, ht, hq, -, ha, hb, -⟩ := admissible_residue4 h
      rw [show ButterflyGS.meaning [w] [[a], [b], [t], [q]] [] =
          [[(a + b) % q], [(a + q - b) * t % q]] by
        simp [ButterflyGS, residueComponent, arg, List.range_succ]]
      unfold ButterflyGS
      rw [inputStore_residue4, run_gsP _ ha hb ht hq, outputStore_residue2]

theorem ButterflyGS.shaped : ButterflyGS.OutputsShaped := by
  intro ps xs hx _ _
  obtain ⟨w, a, b, t, q, rfl, rfl, -, -, -, hq, hpos, -, -, -⟩ := admissible_residue4 hx
  have lt (x : ℕ) : x % q < 2 ^ w := (Nat.mod_lt x hpos).trans hq
  simp [ButterflyGS, Component.Shaped, residueComponent, Component.env, port, arg, List.range_succ, List.lookup, Size.eval, lt]

/-- **`ButterflyGS` on column primitives**, in `Θ(w²)` steps. -/
def ButterflyGS.columns : Impl ButterflyGS :=
  columnsImpl ButterflyGS ButterflyGS.shaped gsP ("w" * "w") ButterflyGS.columns_implements rfl
    ⟨8000, by norm_num, fun ps hps => by
    obtain ⟨w, rfl⟩ := eq_singleton_of_length hps
    have h := exactTime_gsP_bounds w
    have he : ((("w" : Size) * "w").eval 0 (ButterflyGS.env [w])) = w * w := eval_ww w
    rw [he]
    have hw := Nat.le_mul_self w
    constructor
    · nlinarith [h.2]
    · nlinarith [h.1]⟩

end SigabaNeo.Circuit.Word
