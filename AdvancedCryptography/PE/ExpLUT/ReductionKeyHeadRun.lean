import PE.ExpLUT.ReductionOracleKeyChHead

/-!
# The head of `key`: the run with all the buffers it writes

`run_keyHead_full`: as `Oracle.run_keyHead`, and in addition the contents of the tables `tab`,
the modes `mode`, the states `zst` and the table addresses `ust` after the head.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Cslib Arch Oracle

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store)

/-- **The run of the head, with every buffer it writes.** -/
theorem run_keyHead_full (env : String → ℕ) (F : String → List ℕ) (hF : KFits C F)
    (w : List Bool) (hw : w.length ≤ C.L) (hL : C.L < 2 ^ C.W)
    (hq : F "r.q" = fit C.L (bitsToNats w)) (hql : F "r.ql" = [w.length % 2 ^ C.W]) (sv : ℕ)
    (hsel : F "r.sel" = [sv]) :
    ∃ G, Node.runAll (rcircuit C A kA a) kA HB (keyHead C) env (Eg C F ++ s.prefixed ap) =
        pure (Eg C G ++ s.prefixed ap) ∧ KFits C G ∧
      (∀ c, c ∉ ["r.vok", "r.tab", "r.mode", "r.zst", "r.ust", "r.out"] → G c = F c) ∧
      G "r.vok" = [vokV (tpOk (C.oenv "S") (C.oenv "b") (C.oenv "kk") w)
        (decide (bpStates (C.oenv "S") (C.oenv "b")
          ((tableParse (C.oenv "S") (C.oenv "b") (C.oenv "kk") w).getD 1 []) (F "r.xb")
          (C.oenv "kk") ≠ 0)).toNat sv] ∧
      G "r.tab" = (tableParse (C.oenv "S") (C.oenv "b") (C.oenv "kk") w).getD 1 [] ∧
      G "r.mode" = (tableParse (C.oenv "S") (C.oenv "b") (C.oenv "kk") w).getD 2 [] ++
        (F "r.mode").drop ((tableParse (C.oenv "S") (C.oenv "b") (C.oenv "kk") w).getD 2 []).length ∧
      G "r.zst" = (List.range (C.oenv "kk" + 1)).map (bpStates (C.oenv "S") (C.oenv "b")
          ((tableParse (C.oenv "S") (C.oenv "b") (C.oenv "kk") w).getD 1 []) (F "r.xb")) ∧
      G "r.ust" = (List.range (C.oenv "kk")).map (fun i =>
          (bpStates (C.oenv "S") (C.oenv "b")
            ((tableParse (C.oenv "S") (C.oenv "b") (C.oenv "kk") w).getD 1 []) (F "r.xb") i +
            C.oenv "S" * (F "r.xb").getD i 0) % 2 ^ C.oenv "b") := by
  have hs := safe_keyHead C kA env
  simp only [Oracle.keyHead, SafeAll] at hs
  obtain ⟨h1, h2, h3, h4, -⟩ := hs
  obtain ⟨T, M, htp⟩ := tableParse_eq (C.oenv "S") (C.oenv "b") (C.oenv "kk") w
  have hT : (tableParse (C.oenv "S") (C.oenv "b") (C.oenv "kk") w).getD 1 [] = T := by
    rw [htp]; rfl
  have hM : (tableParse (C.oenv "S") (C.oenv "b") (C.oenv "kk") w).getD 2 [] = M := by
    rw [htp]; rfl
  have hTl : T.length = C.oenv "kk" * 2 ^ C.oenv "b" := by
    rw [← hT, length_tab]
  have hword : List.take ((List.take 1 (F "r.ql")).headD 0)
      (natsToBits (fit (C.oenv "L") (List.take (C.oenv "L") (F "r.q")))) = w := by
    rw [hq, hql, oenv_L, List.take_of_length_le (l := fit C.L (bitsToNats w)) (by simp)]
    exact paddedWordRead C.L C.W w hw hL
  obtain ⟨e1, f1⟩ := call_det C A kA a s h1 hF [[tpOk (C.oenv "S") (C.oenv "b") (C.oenv "kk") w], T, M]
    (by simp [Component.randAt, Arch.TableParse, Size.eval])
    (by
      simp (config := {decide := true}) only [Arch.TableParse, Size.eval, rdIns, List.map_cons,
        List.map_nil, List.zip_cons_cons, List.zip_nil_left, Component.env, pt, Index.eval,
        List.sum_nil, add_zero, List.drop_zero, List.lookup_cons, par, port, elem,
        List.getD_cons_zero, List.getD_cons_succ, Option.getD_some, List.lookup_nil,
        String.reduceBEq]
      rw [hword, htp])
  simp only [List.zip_cons_cons, List.zip_nil_left, updAll, List.foldl_cons, List.foldl_nil] at e1 f1
  set F1 := updR kA env (updR kA env (updR kA env F ⟨"r.vok", ⟨.const 0, []⟩⟩
    [tpOk (C.oenv "S") (C.oenv "b") (C.oenv "kk") w]) ⟨"r.tab", ⟨.const 0, []⟩⟩ T)
    ⟨"r.mode", ⟨.const 0, []⟩⟩ M with hF1
  have hl : (F "r.tab").length = C.oenv "kk" * 2 ^ C.oenv "b" := by
    rw [kf_len C hF (ob_tab C), oenv_W]
  have htabF1 : F1 "r.tab" = T := by
    simp only [hF1, updR0']
    simp [Function.update_apply, hTl, hl]
  have htab1 : List.take (C.oenv "kk" * 2 ^ C.oenv "b") (F1 "r.tab") = T := by
    rw [htabF1, ← hTl, List.take_length]
  have hxb1 : F1 "r.xb" = F "r.xb" := by
    simp only [hF1, updR0']
    simp [Function.update_apply]
  have hxbl : (F "r.xb").length = C.oenv "kk" := kf_len C hF (ob_xb C)
  set bp := bpStates (C.oenv "S") (C.oenv "b") T (F "r.xb") with hbp
  set o := (decide (bp (C.oenv "kk") ≠ 0)).toNat with ho
  obtain ⟨e2, f2⟩ := call_det C A kA a s h2 f1
    [(List.range (C.oenv "kk" + 1)).map bp,
     (List.range (C.oenv "kk")).map (fun i => (bp i + C.oenv "S" * (F "r.xb").getD i 0) % 2 ^ C.oenv "b"),
     [o]]
    (by simp [Component.randAt, BPRun, Size.eval])
    (by
      simp (config := {decide := true}) only [BPRun, Size.eval, rdIns, List.map_cons,
        List.map_nil, List.zip_cons_cons, List.zip_nil_left, Component.env, pt, Index.eval,
        List.sum_nil, add_zero, List.drop_zero, List.lookup_cons, par, port, elem,
        List.getD_cons_zero, List.getD_cons_succ, Option.getD_some, List.lookup_nil,
        String.reduceBEq]
      rw [htab1, hxb1, List.take_of_length_le (le_of_eq hxbl)])
  simp only [List.zip_cons_cons, List.zip_nil_left, updAll, List.foldl_cons, List.foldl_nil] at e2 f2
  obtain ⟨e3, f3⟩ := select_own_eq C A kA a s h3 f2
  obtain ⟨e4, f4⟩ := select_own_eq C A kA a s h4 f3
  have hzl : (F1 "r.zst").length = C.oenv "kk" + 1 := kf_len C f1 (ob_zst C)
  have hul : (F1 "r.ust").length = C.oenv "kk" := kf_len C f1 (ob_ust C)
  refine ⟨_, ?_, f4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Oracle.keyHead, Node.runAll_cons, Node.runAll_nil]
    rw [e1, pure_bind, e2, pure_bind, e3, pure_bind, e4, pure_bind]
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
    simp only [hF1, updR0', Function.update_apply, c1, c2, c3, c4, c5, c6, ite_false]
  · have hout1 : (F1 "r.out").length = 1 := kf_len C f1 (ob_out C)
    have hvok0 : (F "r.vok").length = 1 := kf_len C hF (ob_vok C)
    have hselF1 : F1 "r.sel" = [sv] := by
      simp only [hF1, updR0']; simp [Function.update_apply, hsel]
    have hvF1 : F1 "r.vok" = [tpOk (C.oenv "S") (C.oenv "b") (C.oenv "kk") w] := by
      simp only [hF1, updR0']
      simp [Function.update_apply, List.drop_eq_nil_of_le (le_of_eq hvok0)]
    have hoF1 : (F1 "r.out").tail = [] := by
      rw [← List.drop_one]; exact List.drop_eq_nil_of_le (le_of_eq hout1)
    simp only [selR, updR0', Index.eval, Size.eval, List.map_nil, List.sum_nil, add_zero,
      List.drop_zero]
    rw [hT]
    by_cases hsv : sv = 0 <;> by_cases hb0 : bpStates (C.oenv "S") (C.oenv "b") T (F "r.xb") (C.oenv "kk") = 0 <;>
      simp [Function.update_apply, hvok0, hout1, hselF1, vokV, hsv, hb0, hvF1, hoF1, Size.eval, ho, hbp]
  · rw [hT, ← htabF1]
    simp only [selR, updR0', Function.update_apply]
    simp
  · rw [hM]
    have : F1 "r.mode" = M ++ (F "r.mode").drop M.length := by
      simp only [hF1, updR0']; simp [Function.update_apply]
    rw [← this]
    simp only [selR, updR0', Function.update_apply]
    simp
  · rw [hT]
    simp only [selR, updR0', Function.update_apply]
    simp [List.drop_eq_nil_of_le, hzl, hbp]
  · rw [hT]
    simp only [selR, updR0', Function.update_apply]
    simp [List.drop_eq_nil_of_le, hul, hbp]

end AdvancedCryptography.ExpLUT.Red.Key

end
