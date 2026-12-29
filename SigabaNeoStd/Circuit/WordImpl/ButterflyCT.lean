import SigabaNeoStd.Circuit.WordImpl.Basic

/-!
# `ButterflyCT` on column primitives

`ButterflyCT.columns`: `(a + b t) mod q` and `(a + q - (b t mod q)) mod q` in `Θ(w²)` steps, on
nine tapes (`0` the parameter `w`, then `u`; `1` `a`, then `v`; `2` `b`; `3` `t`; `4` `q`; `5` a
copy of `a`; `6` the product; `7` scratch; `8` the counter): pad `a`, `b`, `q` to `w + 2` bits and
copy `a`, the Horner block `mulModB` (`m = b t mod q` on tape `6`), `addModB` (`a := a + m mod q`)
and `subModB` (`a' := a' + q - m mod q`), then clear, unpad and move the outputs.
-/

namespace SigabaNeo.Circuit.Word

open SigabaNeo.Tape SigabaNeo.Tape.Prog

/-- Clear the parameter, pad `a`, `b`, `q` and copy `a`. -/
def ctPre : Prog 9 :=
  seqs (prim (.clear 0)) [prim (.cons 1 false), prim (.cons 1 false), prim (.cons 2 false),
    prim (.cons 2 false), prim (.cons 4 false), prim (.cons 4 false), prim (.copy 5 1)]

/-- Clear `b`, `q` and the product, unpad the outputs and move them to tapes `0` and `1`. -/
def ctPost : Prog 9 :=
  seqs (prim (.clear 2)) [prim (.clear 4), prim (.clear 6), prim (.tail 1), prim (.tail 1),
    prim (.copy 0 1), prim (.tail 5), prim (.tail 5), prim (.copy 1 5), prim (.clear 5)]

/-- `ButterflyCT` on nine tapes. -/
def ctP : Prog 9 :=
  seq ctPre (seq (mulModB 6 2 3 4 7 8) (seq (addModB 1 6 4 7) (seq (subModB 5 6 4 7) ctPost)))

theorem wf_ctP : ctP.WF :=
  ⟨wf_seqs (by trivial) (by prims_tac), wf_mulModB (by decide) (by decide) (by decide),
    wf_addModB _ _ _ _, wf_subModB _ _ _ _, wf_seqs (by trivial) (by prims_tac)⟩

theorem coinFree_ctP : ctP.CoinFree := rfl

theorem obl_ctP : ctP.Obl :=
  .seq (obl_seqs (.prim _) (by prims_tac))
    (.seq (obl_mulModB _ _ _ _ _ _) (.seq (obl_addModB _ _ _ _) (.seq (obl_subModB _ _ _ _)
      (obl_seqs (.prim _) (by prims_tac)))))

theorem run_ctPre (W A B T Q : List Bool) :
    run ctPre (ofList [W, A, B, T, Q]) =
      ofList [[], false :: false :: A, false :: false :: B, T, false :: false :: Q,
        false :: false :: A] := by
  funext i
  fin_cases i <;> simp [ctPre, run_prim, Prim.apply]

/-- **Correctness of the program.** -/
theorem run_ctP (W : List Bool) {w a b t q : ℕ} (ha : a < q) (hb : b < q) (ht : t < 2 ^ w)
    (hq : q < 2 ^ w) :
    run ctP (ofList [W, Component.bitsBE w a, Component.bitsBE w b, Component.bitsBE w t, Component.bitsBE w q]) =
      ofList [Component.bitsBE w ((a + b * t) % q), Component.bitsBE w ((a + q - b * t % q) % q)] := by
  rw [ctP, run_seq, run_ctPre, run_seq]
  set A := false :: false :: Component.bitsBE w a
  set B := false :: false :: Component.bitsBE w b
  set Q := false :: false :: Component.bitsBE w q
  have hAv : bitsVal A = a := bitsVal_pad_bitsBE (ha.trans hq)
  have hBv : bitsVal B = b := bitsVal_pad_bitsBE (hb.trans hq)
  have hQv : bitsVal Q = q := bitsVal_pad_bitsBE hq
  -- the product
  obtain ⟨M, hMl, hMv, hrun⟩ := run_mulModB (r := 6) (a := 2) (b := 3) (q := 4) (c := 7) (n := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ofList [[], A, B, Component.bitsBE w t, Q, A] : Store 9) (m := w + 1)
    (by simp [B]) (by simp [Q]) (by simp [hQv, pow_succ]; omega) (by simp [hBv, hQv, hb])
    (by simp) (by simp)
  have hs₂ : Function.update (Function.update (ofList [[], A, B, Component.bitsBE w t, Q, A] : Store 9) 6 M)
      3 [] = ofList [[], A, B, [], Q, A, M] := by
    funext i; fin_cases i <;> simp
  rw [hrun, hs₂, run_seq]
  simp only [ofList_apply, show ((3 : Fin 9) : ℕ) = 3 from rfl, show ((2 : Fin 9) : ℕ) = 2 from rfl,
    show ((4 : Fin 9) : ℕ) = 4 from rfl, List.getD_cons_succ, List.getD_cons_zero, hBv, hQv,
    bitsVal_bitsBE, Nat.mod_eq_of_lt ht] at hMv
  have hMq : bitsVal M < q := by rw [hMv]; exact Nat.mod_lt _ (by omega)
  -- `u`
  obtain ⟨U, hUl, hUv, hrun'⟩ := run_addModB (x := 1) (y := 6) (q := 4) (c := 7) (by decide)
    (by decide) (by decide) (ofList [[], A, B, [], Q, A, M] : Store 9) (n := w + 1)
    (by simp [A]) (by simpa using hMl) (by simp [Q]) (by simp [hQv, pow_succ]; omega)
    (by simp [hAv, hQv, ha]) (by simpa [hQv] using hMq)
  have hs₃ : Function.update (Function.update (ofList [[], A, B, [], Q, A, M] : Store 9) 7 []) 1 U =
      ofList [[], U, B, [], Q, A, M] := by
    funext i; fin_cases i <;> simp
  rw [hrun', hs₃, run_seq]
  -- `v`
  obtain ⟨V, hVl, hVv, hrun''⟩ := run_subModB (x := 5) (y := 6) (q := 4) (c := 7) (by decide)
    (by decide) (by decide) (by decide) (ofList [[], U, B, [], Q, A, M] : Store 9) (n := w + 1)
    (by simp [A]) (by simpa using hMl) (by simp [Q]) (by simp [hQv, pow_succ]; omega)
    (by simp [hAv, hQv, ha]) (by simpa [hQv] using hMq)
  have hs₄ : Function.update (Function.update (ofList [[], U, B, [], Q, A, M] : Store 9) 7 []) 5 V =
      ofList [[], U, B, [], Q, V, M] := by
    funext i; fin_cases i <;> simp
  rw [hrun'', hs₄]
  have hpost : run ctPost (ofList [[], U, B, [], Q, V, M]) = ofList [U.tail.tail, V.tail.tail] := by
    funext i; fin_cases i <;> simp [ctPost, run_prim, Prim.apply]
  rw [hpost]
  simp only [ofList_apply, show ((1 : Fin 9) : ℕ) = 1 from rfl, show ((5 : Fin 9) : ℕ) = 5 from rfl,
    show ((6 : Fin 9) : ℕ) = 6 from rfl, show ((4 : Fin 9) : ℕ) = 4 from rfl,
    List.getD_cons_succ, List.getD_cons_zero, hAv, hQv, hMv] at hUv hVv
  have hU : bitsVal U < 2 ^ w := by rw [hUv]; exact (Nat.mod_lt _ (by omega)).trans hq
  have hV : bitsVal V < 2 ^ w := by rw [hVv]; exact (Nat.mod_lt _ (by omega)).trans hq
  rw [tail_tail_eq_bitsBE hUl hU, tail_tail_eq_bitsBE hVl hV, hUv, hVv, Nat.add_mod_mod]

/-! ### The implementation -/

theorem canonStore_ct (w : ℕ) :
    canonStore ButterflyCT 9 [w] =
      ofList [Component.bitsBE (Nat.size w) w, Component.bitsBE w 0, Component.bitsBE w 0, Component.bitsBE w 0,
        Component.bitsBE w 0] := by
  rw [canonStore, show ButterflyCT.zeroInputs [w] = [[0], [0], [0], [0]] by
    simp [Component.zeroInputs, ButterflyCT, residueComponent, port, Size.eval]]
  exact inputStore_residue4 9 w 0 0 0 0

theorem maxLen_canonStore_ct (w : ℕ) : maxLen (canonStore ButterflyCT 9 [w]) ≤ w := by
  rw [canonStore_ct]
  exact maxLen_ofList_le (by simp [size_le_self])

theorem exactTime_ctP_bounds (w : ℕ) :
    w * (2 * w + 8) ≤ exactTime ctP (canonStore ButterflyCT 9 [w]) ∧
      exactTime ctP (canonStore ButterflyCT 9 [w]) ≤ 300 * (w + 5) ^ 2 := by
  constructor
  · rw [canonStore_ct, ctP, exactTime_seq, exactTime_seq, run_ctPre]
    have h := le_exactTime_mulModB (r := 6) (a := 2) (b := 3) (q := 4) (c := 7) (n := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (ofList [[], false :: false :: Component.bitsBE w 0, false :: false :: Component.bitsBE w 0,
        Component.bitsBE w 0, false :: false :: Component.bitsBE w 0, false :: false :: Component.bitsBE w 0] : Store 9)
    simp only [ofList_apply, show ((3 : Fin 9) : ℕ) = 3 from rfl,
      show ((2 : Fin 9) : ℕ) = 2 from rfl, List.getD_cons_succ, List.getD_cons_zero,
      Component.length_bitsBE, List.length_cons] at h
    have : w * (2 * w + 8) = w * (2 * (w + 1 + 1) + 4) := by ring
    omega
  · refine (exactTime_le_timeBound ctP coinFree_ctP w _ (maxLen_canonStore_ct w)).trans ?_
    have hM := timeBound_mulModB_le (k := 9) 6 2 3 4 7 8 (lenBound ctPre w)
    simp only [ctP, ctPre, ctPost, seqs, timeBound, lenBound, Prim.pad, Prim.grow,
      lenBound_mulModB, lenBound_addModB, timeBound_addModB, lenBound_subModB, timeBound_subModB,
      add_zero] at hM ⊢
    nlinarith

/-- The machine of `ButterflyCT.columns`. -/
noncomputable abbrev ButterflyCT.columnsMachine : ComponentMachine := componentMachine (relay ButterflyCT ctP)

theorem ButterflyCT.columns_implements :
    ButterflyCT.columnsMachine.Implements ButterflyCT
      fun ps => exactTime (relay ButterflyCT ctP) (canonStore ButterflyCT 9 ps) :=
  implements_componentMachine ButterflyCT ctP wf_ctP coinFree_ctP obl_ctP
    (fun _ => rfl) (by decide) fun ps xs h => by
      obtain ⟨w, a, b, t, q, rfl, rfl, -, -, ht, hq, -, ha, hb, -⟩ := admissible_residue4 h
      rw [show ButterflyCT.meaning [w] [[a], [b], [t], [q]] [] =
          [[(a + b * t) % q], [(a + q - b * t % q) % q]] by
        simp [ButterflyCT, residueComponent, arg, List.range_succ]]
      unfold ButterflyCT
      rw [inputStore_residue4, run_ctP _ ha hb ht hq, outputStore_residue2]

theorem ButterflyCT.shaped : ButterflyCT.OutputsShaped := by
  intro ps xs hx _ _
  obtain ⟨w, a, b, t, q, rfl, rfl, -, -, -, hq, hpos, -, -, -⟩ := admissible_residue4 hx
  have lt (x : ℕ) : x % q < 2 ^ w := (Nat.mod_lt x hpos).trans hq
  simp [ButterflyCT, Component.Shaped, residueComponent, Component.env, port, arg, List.range_succ, List.lookup, Size.eval, lt]

/-- **`ButterflyCT` on column primitives**, in `Θ(w²)` steps. -/
def ButterflyCT.columns : Impl ButterflyCT :=
  columnsImpl ButterflyCT ButterflyCT.shaped ctP ("w" * "w") ButterflyCT.columns_implements rfl
    ⟨8000, by norm_num, fun ps hps => by
    obtain ⟨w, rfl⟩ := eq_singleton_of_length hps
    have h := exactTime_ctP_bounds w
    have he : ((("w" : Size) * "w").eval 0 (ButterflyCT.env [w])) = w * w := eval_ww w
    rw [he]
    have hw := Nat.le_mul_self w
    constructor
    · nlinarith [h.2]
    · nlinarith [h.1]⟩

end SigabaNeo.Circuit.Word
