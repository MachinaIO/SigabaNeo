import SigabaNeoStd.Machines.Prog.ExactRun
import SigabaNeoStd.Machines.Prog.ToPTM

/-!
# Exact halting steps of the leaf machines

The column machine of a primitive, the one-step halting machine, the loader and the emitter halt
at known steps (`colTM_runFrom`, `haltTM_runFrom`, `loadTM_runFrom`, `emitTM_runFrom`). Those
results give the configuration *at* the halting step; here we show that it is the **first**
halting step, by exhibiting a live configuration one step earlier.

## Main results

* `colTM_haltsAt`: the column machine first halts at step `2 (maxLen s + e) + 3`.
* `haltTM_haltsAt`, `loadTM_haltsAt`, `emitTM_haltsAt`: steps `1`, `2 |x| + 2`, `2 |s o| + 2`.
* `exactWords_colTM`, `exactWords_haltTM`: the same, as `Exact.ExactWords` of their embeddings.
-/

namespace SigabaNeo.Tape

open Cslib Turing MultiTapeMachine MultiTapePTM

variable {k : ℕ}

namespace ColSpec

variable (S : ColSpec k) (x : List Bool) (out : List Bool)

/-- The step at cell `-1` enters the final state. -/
theorem run_end_one (cs : List (Col k)) (u : U) :
    (colTM S).runFrom (ccfg x (some (.main u)) cs (-1) out) 1 =
      ccfg x (some (.post u)) cs 0 out := by
  rw [runFrom_one, MultiTapeTM.step_of_state rfl, colTM, MultiTapeTM.tr_ofTr,
    workTapeSymbols_ccfg_neg]
  simp only [tr, isBlank_blankCol, ↓reduceIte]
  rw [apply_colAct_neg]
  simp

/-- One step before halting, the column machine is live. -/
theorem colTM_live_pred (s : Store k) :
    ((colTM S).runFrom (wordsCfg x (some (colTM S).q₀) s out) (2 * (maxLen s + S.e) + 2)).state ≠
      none := by
  set P := maxLen s with hP
  have hq : (colTM S).q₀ = .scan S.u₀ := rfl
  have horig : ∀ c ∈ cols s P, isBlank c = false := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    exact colAt_ne_blank s (List.mem_range.mp hp)
  rw [hq, wordsCfg_eq_ccfg x _ s (show maxLen s ≤ P + (S.e + 1) by omega),
    cols_eq_append s le_rfl]
  -- the forward pass over the words
  have hscan := S.run_scan x out [] (cols s P) (List.replicate (S.e + 1) blankCol) S.u₀ horig
    (by simp)
  simp only [List.nil_append, List.length_nil, length_cols, zero_add,
    CharP.cast_eq_zero] at hscan
  set F₁ := S.fwdRun S.u₀ (cols s P) with hF₁
  have hF₁ne := S.fwdRun_ne_blank S.u₀ (cols s P) horig
  have hF₁len : F₁.2.length = P := by rw [hF₁, length_fwdRun, length_cols]
  have hcolsE : cols s (P + S.e) = cols s P ++ List.replicate S.e blankCol :=
    cols_eq_append s le_rfl S.e
  have hlenP : P < (F₁.2 ++ List.replicate (S.e + 1) blankCol).length := by simp [hF₁len]
  have hgetP : (F₁.2 ++ List.replicate (S.e + 1) blankCol)[P] = blankCol := by
    simp [List.getElem_append_right, hF₁len]
  rcases Nat.eq_zero_or_pos S.e with he | he
  · -- no padding
    rw [show 2 * (P + S.e) + 2 = P + (1 + (P + 1)) by omega, runFrom_add, hscan, runFrom_add,
      runFrom_one, step_ccfg' S x out _ _ _ P rfl hlenP, hgetP]
    have hnot : ¬ 0 < S.e := by omega
    simp only [tr, isBlank_blankCol, ↓reduceIte, hnot, ↓reduceDIte]
    rw [apply_colAct x _ _ _ hlenP]
    have hset : (F₁.2 ++ List.replicate (S.e + 1) blankCol).set P blankCol =
        F₁.2 ++ [blankCol] := by
      simp [List.set_append_right, hF₁len, he]
    rw [hset, SignType.coe_neg, SignType.coe_one, ← sub_eq_add_neg]
    have hmain := S.run_main x out F₁.2 [blankCol] F₁.1 hF₁ne
    rw [hF₁len] at hmain
    rw [runFrom_add, hmain, run_end_one]
    simp [ccfg]
  · -- padding: the forward pass over it, then the backward pass over it
    set F₂ := S.fwdRun (S.fwd F₁.1 blankCol).1 (List.replicate (S.e - 1) blankCol) with hF₂
    have hF : S.fwdRun S.u₀ (cols s (P + S.e)) =
        (F₂.1, F₁.2 ++ ((S.fwd F₁.1 blankCol).2 :: F₂.2)) := by
      rw [hcolsE, fwdRun_append, ← hF₁, show S.e = (S.e - 1) + 1 by omega,
        List.replicate_succ]
      simp [fwdRun, hF₂]
    have hF₂len : ((S.fwd F₁.1 blankCol).2 :: F₂.2).length = S.e := by
      simp [hF₂, length_fwdRun]; omega
    rw [show 2 * (P + S.e) + 2 = P + (1 + ((S.e - 1 + 1) + ((S.e - 1 + 1) + (P + 1)))) by omega,
      runFrom_add, hscan, runFrom_add, runFrom_one, step_ccfg' S x out _ _ _ P rfl hlenP, hgetP]
    simp only [tr, isBlank_blankCol, ↓reduceIte, he, ↓reduceDIte]
    rw [apply_colAct x _ _ _ hlenP]
    have hset : (F₁.2 ++ List.replicate (S.e + 1) blankCol).set P (S.fwd F₁.1 blankCol).2 =
        (F₁.2 ++ [(S.fwd F₁.1 blankCol).2]) ++ List.replicate (S.e - 1 + 1) blankCol := by
      rw [show S.e + 1 = (S.e - 1 + 1) + 1 by omega, List.replicate_succ]
      simp [List.set_append_right, hF₁len]
    rw [hset]
    have hpad := S.run_pad x out (F₁.2 ++ [(S.fwd F₁.1 blankCol).2]) (S.fwd F₁.1 blankCol).1
      (S.e - 1) ⟨0, he⟩ (by simp; omega)
    simp only [List.length_append, List.length_singleton, hF₁len] at hpad
    rw [runFrom_add, show ((P : ℤ) + ((1 : SignType) : ℤ)) = ((P + 1 : ℕ) : ℤ) by simp, hpad,
      ← hF₂]
    have hback := S.run_back x out F₁.2 ((S.fwd F₁.1 blankCol).2 :: F₂.2) [blankCol] F₂.1
      (S.e - 1) (by omega) (by rw [hF₂len]; omega)
    rw [hF₁len] at hback
    have hpos : ((P + 1 : ℕ) : ℤ) + ((S.e - 1 : ℕ) : ℤ) - 1 = ((P + (S.e - 1) : ℕ) : ℤ) := by
      omega
    have hpre : F₁.2 ++ [(S.fwd F₁.1 blankCol).2] ++ F₂.2 ++ [blankCol] =
        F₁.2 ++ ((S.fwd F₁.1 blankCol).2 :: F₂.2) ++ [blankCol] := by simp
    rw [runFrom_add, hpos, hpre, hback, runFrom_add]
    set M := S.bwdRun F₂.1 ((S.fwd F₁.1 blankCol).2 :: F₂.2) with hM
    have hmain := S.run_main x out F₁.2 (M.2 ++ [blankCol]) M.1 hF₁ne
    rw [hF₁len] at hmain
    rw [List.append_assoc, hmain, run_end_one]
    simp [ccfg]

/-- **The column machine first halts at step `2 (maxLen s + e) + 3`.** -/
theorem colTM_haltsAt (s : Store k) :
    (colTM S).HaltsAt (wordsCfg x (some (colTM S).q₀) s out) (2 * (maxLen s + S.e) + 3) :=
  Exact.haltsAt_of_pred (S.colTM_live_pred x out s) (by rw [S.colTM_runFrom x out s]; rfl)

end ColSpec

/-- **A primitive is exact**: its column machine takes the store `s` to `p.apply s` in exactly
`2 (maxLen s + p.pad) + 3` steps. -/
theorem Prim.exactWords (p : Prim k) (x : List Bool) (s : Store k) (out : List Bool) :
    Exact.ExactWords (ofDeterministic (colTM p.spec) : MultiTapePTM k Bool (CQ p.spec.e) Empty) x s
      out (2 * (maxLen s + p.pad) + 3) (p.apply s) := by
  rw [← p.spec_e]
  refine Exact.ExactWords.ofDeterministic (p.spec.colTM_haltsAt x out s) ?_
  rw [p.spec.colTM_runFrom x out s]
  exact ccfg_eq_wordsCfg x none _ _ (p.result s) out

/-- Dropping the first bit of tape `i` is exact. -/
theorem exactWords_tail (i : Fin k) (x : List Bool) (s : Store k) (out : List Bool) :
    Exact.ExactWords (ofDeterministic (colTM (tailSpec i)) :
      MultiTapePTM k Bool (CQ (tailSpec i).e) Empty) x s out (2 * maxLen s + 3) (tailAt i s) := by
  have h := (Prim.tail i).exactWords x s out
  simpa [Prim.pad, Prim.apply, tailAt, Prim.spec] using h

/-- The halting machine first halts at step `1`. -/
theorem haltTM_haltsAt (x : List Bool) (s : Store k) (out : List Bool) :
    (haltTM k).HaltsAt (wordsCfg x (some (haltTM k).q₀) s out) 1 :=
  Exact.haltsAt_of_pred (t := 0) (Option.some_ne_none _) (by rw [haltTM_runFrom]; rfl)

theorem exactWords_haltTM (x : List Bool) (s : Store k) (out : List Bool) :
    Exact.ExactWords (ofDeterministic (haltTM k) : MultiTapePTM k Bool Unit Empty) x s out 1 s :=
  Exact.ExactWords.ofDeterministic (haltTM_haltsAt x s out) (haltTM_runFrom x s out)

/-! ### The loader and the emitter -/

/-- The rewinding phase of the loader is live until its last step. -/
theorem load_back_live (i₀ : Fin k) (x : List Bool) (s : Store k) (out : List Bool) :
    ∀ j (hj : j ≤ x.length),
      ((loadTM i₀).runFrom (ldCfg i₀ x (some true) j (by omega) s x ((j : ℤ) - 1) out) j).state ≠
        none := by
  intro j
  induction j with
  | zero => intro _; exact Option.some_ne_none _
  | succ j ih =>
    intro hj
    rw [show ∀ c, (loadTM i₀).runFrom c (j + 1) = (loadTM i₀).runFrom ((loadTM i₀).step c) j from
      fun c => Function.iterate_succ_apply _ _ _, loadTM_step]
    have hsym : (ldCfg i₀ x (some true) (j + 1) (by omega) s x (((j + 1 : ℕ) : ℤ) - 1)
        out).inputSymbol = some x[j] := inputSymbolInner j (by simp [ldCfg]; omega) (by omega)
    rw [hsym]
    simp only [ldTr]
    rw [apply_ldAct i₀ x _ _ _ s _ _ out (-1) (-1) _ j (by omega) ?_ none x rfl]
    · have hpos : (((j + 1 : ℕ) : ℤ) - 1 + ((-1 : SignType) : ℤ)) = (j : ℤ) - 1 := by
        simp only [SignType.coe_neg, SignType.coe_one]; push_cast; ring
      rw [hpos]
      exact ih (by omega)
    · apply Fin.ext
      have h := val_moveInputPos_eq (⟨j + 1, by omega⟩ : Fin (x.length + 2)) (-1)
      simp only [SignType.coe_neg, SignType.coe_one] at h
      simp only
      omega

/-- **The loader first halts at step `2 |x| + 2`.** -/
theorem loadTM_haltsAt (i₀ : Fin k) (x : List Bool) (s : Store k) (hs : s i₀ = [])
    (out : List Bool) :
    (loadTM i₀).HaltsAt (wordsCfg x (some (loadTM i₀).q₀) s out) (2 * x.length + 2) := by
  refine Exact.haltsAt_of_pred (t := 2 * x.length + 1) ?_
    (by rw [loadTM_runFrom i₀ x s hs out]; rfl)
  have hstart : (wordsCfg x (some (loadTM i₀).q₀) s out : Cfg k Bool Bool x) =
      ldCfg i₀ x (some false) 1 (by omega) s [] 0 out := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl
    · funext t
      by_cases ht : t = i₀
      · subst ht; simp [ldCfg, hs, wordsCfg]
      · simp [ldCfg, ht, wordsCfg]
    · funext t
      by_cases ht : t = i₀
      · subst ht; simp [ldCfg, wordsCfg]
      · simp [ldCfg, wordsCfg]
  rw [hstart, show 2 * x.length + 1 = x.length + (1 + x.length) by omega, loadTM_runFrom_add,
    load_copy i₀ x s out x.length le_rfl, loadTM_runFrom_add, loadTM_runFrom_one, loadTM_step]
  have hsym : (ldCfg i₀ x (some false) (1 + x.length) (by omega) s (x.take x.length) x.length
      out).inputSymbol = none := inputSymbol_eq_none_of_boundary (Or.inr (by simp [ldCfg]; omega))
  rw [hsym, List.take_length]
  simp only [ldTr]
  rw [apply_ldAct i₀ x _ _ _ s _ _ out (-1) (-1) _ x.length (by omega) ?_ none x rfl]
  · have hpos : ((x.length : ℤ) + ((-1 : SignType) : ℤ)) = (x.length : ℤ) - 1 := by
      simp only [SignType.coe_neg, SignType.coe_one]; ring
    rw [hpos]
    exact load_back_live i₀ x s out x.length le_rfl
  · apply Fin.ext
    have h := val_moveInputPos_eq (⟨1 + x.length, by omega⟩ : Fin (x.length + 2)) (-1)
    simp only [SignType.coe_neg, SignType.coe_one] at h
    simp only
    omega

/-- The rewinding phase of the emitter is live until its last step. -/
theorem emit_back_live (o : Fin k) (x : List Bool) (s : Store k) (out : List Bool) :
    ∀ j, j ≤ (s o).length →
      ((emitTM o).runFrom (emCfg o x (some true) s ((j : ℤ) - 1) out) j).state ≠ none := by
  intro j
  induction j with
  | zero => intro _; exact Option.some_ne_none _
  | succ j ih =>
    intro hj
    rw [show ∀ c, (emitTM o).runFrom c (j + 1) = (emitTM o).runFrom ((emitTM o).step c) j from
      fun c => Function.iterate_succ_apply _ _ _, emitTM_step]
    have hsym : tapeOfList (s o) (Function.update (fun _ => (0 : ℤ)) o (((j + 1 : ℕ) : ℤ) - 1) o) =
        some (s o)[j] := by simp
    simp only [emTr, hsym]
    rw [apply_emAct, Option.toList_none, List.append_nil]
    have hpos : (((j + 1 : ℕ) : ℤ) - 1 + ((-1 : SignType) : ℤ)) = (j : ℤ) - 1 := by
      simp only [SignType.coe_neg, SignType.coe_one]; push_cast; ring
    rw [hpos]
    exact ih (by omega)

/-- **The emitter first halts at step `2 |s o| + 2`.** -/
theorem emitTM_haltsAt (o : Fin k) (x : List Bool) (s : Store k) (out : List Bool) :
    (emitTM o).HaltsAt (wordsCfg x (some (emitTM o).q₀) s out) (2 * (s o).length + 2) := by
  refine Exact.haltsAt_of_pred (t := 2 * (s o).length + 1) ?_
    (by rw [emitTM_runFrom o x s out]; rfl)
  have hstart : (wordsCfg x (some (emitTM o).q₀) s out : Cfg k Bool Bool x) =
      emCfg o x (some false) s 0 out := by
    refine Cfg.ext rfl rfl rfl ?_ rfl
    funext t
    by_cases ht : t = o
    · subst ht; simp [emCfg]
    · simp [emCfg]
  rw [hstart, show 2 * (s o).length + 1 = (s o).length + (1 + (s o).length) by omega,
    emitTM_runFrom_add, emit_fwd o x s out _ le_rfl, emitTM_runFrom_add, emitTM_runFrom_one,
    emitTM_step]
  have hsym : tapeOfList (s o) (Function.update (fun _ => (0 : ℤ)) o ((s o).length : ℤ) o) =
      none := by simp
  simp only [emTr, hsym]
  rw [apply_emAct]
  have hpos : (((s o).length : ℤ) + ((-1 : SignType) : ℤ)) = ((s o).length : ℤ) - 1 := by
    simp only [SignType.coe_neg, SignType.coe_one]; ring
  rw [hpos]
  exact emit_back_live o x s _ (s o).length le_rfl

end SigabaNeo.Tape
