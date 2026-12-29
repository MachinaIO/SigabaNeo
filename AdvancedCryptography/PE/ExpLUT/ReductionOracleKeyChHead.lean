import PE.ExpLUT.ReductionOracleKeyChMid
import PE.ExpLUT.ReductionOracleKeyChBP
import PE.ExpLUT.ReductionOracleSelChanFits
import PE.ExpLUT.RunStepParse
import PE.ExpLUT.RunStepHead

/-!
# The key channel: the head and the end of `key`

`call_own_eq`, `select_own_eq`: a safe call or selection on own buffers, with the values it writes.
`run_keyHead`: the head parses the query word `w` (`TableParse`), runs the tables on the attribute
bytes (`BPRun`) and leaves in `vok` the bit `vokV tp out sel` (zero unless the parse succeeded,
the run outputs `1` and an attribute is selected). `run_keyEnd`: the end writes `Kn` or `zw` into
`al` by `vok`.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Cslib Arch

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store)

theorem HB_coins_zero_k : (HB.coins 0 : NB (List Bool)) = pure [] := by
  apply OptionT.ext
  simp [HB, SigabaNeo.Circuit.Ops.coins_zero, ProbComp.eval_pure, OptionT.lift]

/-- **A safe call on own buffers, with its values.** -/
theorem call_own_eq {op : Op} {ps : List Size} {ins outs : List Ref} {env : String → ℕ}
    {F : String → List ℕ} (hsafe : Safe (oimp C) kA (.call op ps ins outs) env) (hF : KFits C F) :
    Node.run (rcircuit C A kA a) kA HB (.call op ps ins outs) env (Eg C F ++ s.prefixed ap) =
      (HB.coins (op.component.randAt (ps.map (·.eval kA env))) >>= fun cs =>
        pure (Eg C (updAll kA env F (outs.zip (op.component.meaning (ps.map (·.eval kA env))
          (rdIns kA env F op ps ins) cs))) ++ s.prefixed ap)) ∧
    ∀ cs, KFits C (updAll kA env F (outs.zip (op.component.meaning (ps.map (·.eval kA env))
          (rdIns kA env F op ps ins) cs))) := by
  obtain ⟨hli, hlo, hin, hreq, hshape, hout⟩ := hsafe
  have hin' : ∀ q ∈ op.component.inputs.zip ins, q.2.buf ∈ ownNames C ∧
      q.2.idx.eval kA env + q.1.count.eval 0 (op.component.env (ps.map (·.eval kA env))) ≤
        (F q.2.buf).length ∧ ownW C q.2.buf ≤ q.1.width.eval 0 (op.component.env (ps.map (·.eval kA env))) := by
    intro q hq
    obtain ⟨bf, hbf, hi, hw⟩ := (bufOK_iff _ _).mp (hin q hq)
    obtain ⟨g1, g2, g3, -, g5, g6⟩ := oimp_buf C A kA a hbf
    refine ⟨g1, ?_, by rw [← g6 kA env]; exact hw⟩
    rw [g5 kA env] at hi
    have := (hF bf g2).1
    rw [g3] at this
    rw [this]; exact hi
  have hout' : ∀ cs, ∀ w ∈ outs.zip (op.component.meaning (ps.map (·.eval kA env))
      (rdIns kA env F op ps ins) cs), w.1.buf ∈ ownNames C ∧
        w.1.idx.eval kA env + w.2.length ≤ (F w.1.buf).length ∧ ∀ y ∈ w.2, y < 2 ^ ownW C w.1.buf := by
    intro cs w hw
    obtain ⟨hyl, hyw⟩ := hshape (rdIns kA env F op ps ins) cs
    obtain ⟨p, hp1, hp2⟩ := mem_zip3 op.component.outputs outs _ hlo hyl w hw
    obtain ⟨bf, hbf, hi, hwd⟩ := (bufOK_iff _ _).mp (hout _ hp1)
    obtain ⟨g1, g2, g3, -, g5, g6⟩ := oimp_buf C A kA a hbf
    obtain ⟨k1, k2⟩ := hyw _ hp2
    refine ⟨g1, ?_, fun y hy => ?_⟩
    · have := (hF bf g2).1
      rw [g3] at this
      rw [this, k1, ← g5 kA env]; exact hi
    · exact lt_of_lt_of_le (k2 y hy) (Nat.pow_le_pow_right (by norm_num) (by rw [← g6 kA env]; exact hwd))
  refine ⟨run_call_own C A kA a op ps ins outs env F s hli hlo
    (fun q hq => ⟨(hin' q hq).1, (hin' q hq).2.1⟩)
    (by
      intro q hq x hx
      rw [rdIns, zip_map_zip] at hq
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      obtain ⟨h1, -, h3⟩ := hin' q' hq'
      have hxF : x ∈ F q'.2.buf := List.mem_of_mem_drop (List.mem_of_mem_take hx)
      obtain ⟨bf, hbf, -⟩ := (bufOK_iff _ _).mp (hin q' hq')
      obtain ⟨-, g2, g3, -⟩ := oimp_buf C A kA a hbf
      have := (hF bf g2).2
      rw [g3] at this
      exact lt_of_lt_of_le (this x hxF) (Nat.pow_le_pow_right (by norm_num) h3))
    (hreq _) (fun cs => ⟨by rw [(hshape _ cs).1, hlo], hout' cs⟩), fun cs => ?_⟩
  obtain ⟨u1, u2, -⟩ := updAll_props C kA env _ F (hout' cs)
  exact kfits_upd C hF u1 u2

/-- The reference a selection reads. -/
def selR (F : String → List ℕ) (kA : ℕ) (env : String → ℕ) (c x y : Ref) : Ref :=
  if (((F c.buf).drop (c.idx.eval kA env)).take 1).headD 0 ≠ 0 then x else y

/-- **A safe selection on own buffers, with its value.** -/
theorem select_own_eq {d c x y : Ref} {env : String → ℕ} {F : String → List ℕ}
    (hsafe : Safe (oimp C) kA (.select d c x y) env) (hF : KFits C F) :
    Node.run (rcircuit C A kA a) kA HB (.select d c x y) env (Eg C F ++ s.prefixed ap) =
      pure (Eg C (updR kA env F d (((F (selR F kA env c x y).buf).drop
        ((selR F kA env c x y).idx.eval kA env)).take 1)) ++ s.prefixed ap) ∧
    KFits C (updR kA env F d (((F (selR F kA env c x y).buf).drop
        ((selR F kA env c x y).idx.eval kA env)).take 1)) := by
  obtain ⟨hc1, ha1, hb1⟩ := hsafe
  obtain ⟨bc, hbc, hic⟩ := (bufOK_iff _ _).mp hc1
  obtain ⟨c1, c2, c3, -, c5, -⟩ := oimp_buf C A kA a hbc
  have hlC := (hF bc c2).1; rw [c3] at hlC
  rw [c5] at hic
  have key : ∀ r : Ref, MoveOK (oimp C) kA env r d 1 →
      ((readRef kA (Eg C F ++ s.prefixed ap) env r 1 : NB (List ℕ)) >>= fun ys =>
          writeRef (rcircuit C A kA a) kA (Eg C F ++ s.prefixed ap) env d ys) =
        pure (Eg C (updR kA env F d (((F r.buf).drop (r.idx.eval kA env)).take 1)) ++
          s.prefixed ap) ∧
      KFits C (updR kA env F d (((F r.buf).drop (r.idx.eval kA env)).take 1)) := by
    intro r hr
    obtain ⟨b1, hb1, h1⟩ := (bufOK_iff _ _).mp hr
    obtain ⟨b2, hb2, hi1, hi2, hw⟩ := (bufOK_iff _ _).mp h1
    obtain ⟨s1, s2, s3, -, s5, s6⟩ := oimp_buf C A kA a hb1
    obtain ⟨d1, d2, d3, -, d5, d6⟩ := oimp_buf C A kA a hb2
    have hlS := (hF b1 s2).1; rw [s3] at hlS
    have hwS := (hF b1 s2).2; rw [s3] at hwS
    have hlD := (hF b2 d2).1; rw [d3] at hlD
    rw [s5] at hi1; rw [d5] at hi2; rw [s6, d6] at hw
    rw [readRef_Eg C kA F _ env r 1 s1 (by rw [hlS]; exact hi1), pure_bind]
    have hw' : ∀ z ∈ ((F r.buf).drop (r.idx.eval kA env)).take 1, z < 2 ^ ownW C d.buf :=
      fun z hz => lt_of_lt_of_le (hwS z (List.mem_of_mem_drop (List.mem_of_mem_take hz)))
        (Nat.pow_le_pow_right (by norm_num) hw)
    have hbd : d.idx.eval kA env + (((F r.buf).drop (r.idx.eval kA env)).take 1).length ≤
        (F d.buf).length := by
      rw [hlD]; refine le_trans ?_ hi2; simp
    refine ⟨writeRef_rg C A kA a kA F s env d _ d1 hbd hw', ?_⟩
    obtain ⟨u1, u2, -⟩ := updR_props C kA env F d _ hbd hw'
    exact kfits_upd C hF u1 u2
  rw [Node.run, readRef_Eg C kA F _ env c 1 c1 (by rw [hlC]; exact hic), pure_bind]
  unfold selR
  split
  · exact key x ha1
  · exact key y hb1

theorem call_det {op : Op} {ps : List Size} {ins outs : List Ref} {env : String → ℕ}
    {F : String → List ℕ} (hsafe : Safe (oimp C) kA (.call op ps ins outs) env) (hF : KFits C F)
    (ys : List (List ℕ)) (hr : op.component.randAt (ps.map (·.eval kA env)) = 0)
    (hy : op.component.meaning (ps.map (·.eval kA env)) (rdIns kA env F op ps ins) [] = ys) :
    Node.run (rcircuit C A kA a) kA HB (.call op ps ins outs) env (Eg C F ++ s.prefixed ap) =
      pure (Eg C (updAll kA env F (outs.zip ys)) ++ s.prefixed ap) ∧
    KFits C (updAll kA env F (outs.zip ys)) := by
  obtain ⟨e, f⟩ := call_own_eq C A kA a s hsafe hF
  rw [e, hr, HB_coins_zero_k, pure_bind, hy]
  exact ⟨rfl, hy ▸ f []⟩

theorem kf_len {F : String → List ℕ} (hF : KFits C F) {nm nm' : String} {l : ℕ} {w' : Size}
    (h : (oimp C).buffer? nm = some ⟨nm', .const l, w'⟩) : (F nm).length = l := by
  have hmem := List.mem_of_find?_eq_some h
  have hname : nm' = nm := by simpa using List.find?_some h
  subst hname
  have := (hF _ hmem).1
  have hf := find_own C _ (List.mem_filter.mp hmem).1
  simp only [ownL, hf] at this
  simpa [Size.eval] using this

theorem updR0 (env : String → ℕ) (F : String → List ℕ) (r : Ref) (ys : List ℕ)
    (h : r.idx.eval kA env = 0) :
    updR kA env F r ys = Function.update F r.buf (ys ++ (F r.buf).drop ys.length) := by
  simp [updR, h]

theorem updR0' (env : String → ℕ) (F : String → List ℕ) (nm : String) (ys : List ℕ) :
    updR kA env F ⟨nm, ⟨.const 0, []⟩⟩ ys = Function.update F nm (ys ++ (F nm).drop ys.length) := by
  simp [updR, Index.eval, Size.eval]

theorem length_tab (S b T : ℕ) (w : List Bool) :
    ((tableParse S b T w).getD 1 []).length = T * 2 ^ b := by
  unfold tableParse
  split
  · cases T with
    | zero => simp [zeros]
    | succ t => simp [List.length_flatMap, Nat.mul_comm]
  · simp [zeros]

/-- The validity bit after the head. -/
def vokV (tp o sv : ℕ) : ℕ := if sv ≠ 0 then (if o ≠ 0 then tp else o) else sv

theorem run_keyHead (env : String → ℕ) (F : String → List ℕ) (hF : KFits C F) (w : List Bool)
    (hw : w.length ≤ C.L) (hL : C.L < 2 ^ C.W) (hq : F "r.q" = fit C.L (bitsToNats w))
    (hql : F "r.ql" = [w.length % 2 ^ C.W]) (sv : ℕ) (hsel : F "r.sel" = [sv]) :
    ∃ G, Node.runAll (rcircuit C A kA a) kA HB (keyHead C) env (Eg C F ++ s.prefixed ap) =
        pure (Eg C G ++ s.prefixed ap) ∧ KFits C G ∧
      (∀ c, c ∉ ["r.vok", "r.tab", "r.mode", "r.zst", "r.ust", "r.out"] → G c = F c) ∧
      G "r.vok" = [vokV (tpOk (C.oenv "S") (C.oenv "b") (C.oenv "kk") w)
        (decide (bpStates (C.oenv "S") (C.oenv "b")
          ((tableParse (C.oenv "S") (C.oenv "b") (C.oenv "kk") w).getD 1 []) (F "r.xb")
          (C.oenv "kk") ≠ 0)).toNat sv] := by
  have hs := safe_keyHead C kA env
  simp only [keyHead, SafeAll] at hs
  obtain ⟨h1, h2, h3, h4, -⟩ := hs
  obtain ⟨T, M, htp⟩ := tableParse_eq (C.oenv "S") (C.oenv "b") (C.oenv "kk") w
  have hT : (tableParse (C.oenv "S") (C.oenv "b") (C.oenv "kk") w).getD 1 [] = T := by
    rw [htp]; rfl
  have hTl : T.length = C.oenv "kk" * 2 ^ C.oenv "b" := by
    rw [← hT, length_tab]
  have hword : List.take ((List.take 1 (F "r.ql")).headD 0)
      (natsToBits (fit (C.oenv "L") (List.take (C.oenv "L") (F "r.q")))) = w := by
    rw [hq, hql, oenv_L, List.take_of_length_le (l := fit C.L (bitsToNats w)) (by simp)]
    exact tableWordRead C.L C.W w hw hL
  obtain ⟨e1, f1⟩ := call_det C A kA a s h1 hF [[tpOk (C.oenv "S") (C.oenv "b") (C.oenv "kk") w], T, M]
    (by simp [Component.randAt, Arch.TableParse, Size.eval])
    (by
      simp (config := {decide := true}) only [Arch.TableParse, Size.eval, rdIns, List.map_cons,
        List.map_nil, List.zip_cons_cons, List.zip_nil_left, Component.env, Arch.pt, Index.eval,
        List.sum_nil, add_zero, List.drop_zero, List.lookup_cons, par, port, elem,
        List.getD_cons_zero, List.getD_cons_succ, Option.getD_some, List.lookup_nil,
        String.reduceBEq]
      rw [hword, htp])
  simp only [List.zip_cons_cons, List.zip_nil_left, updAll, List.foldl_cons, List.foldl_nil] at e1 f1
  set F1 := updR kA env (updR kA env (updR kA env F ⟨"r.vok", ⟨.const 0, []⟩⟩
    [tpOk (C.oenv "S") (C.oenv "b") (C.oenv "kk") w]) ⟨"r.tab", ⟨.const 0, []⟩⟩ T)
    ⟨"r.mode", ⟨.const 0, []⟩⟩ M with hF1
  have hvok1 : (F1 "r.vok").length = 1 := by rw [kf_len C f1 (ob_vok C)]
  have htab1 : List.take (C.oenv "kk" * 2 ^ C.oenv "b") (F1 "r.tab") = T := by
    have hl : (F "r.tab").length = C.oenv "kk" * 2 ^ C.oenv "b" := by
      rw [kf_len C hF (ob_tab C), oenv_W]
    simp only [hF1, updR0']
    simp [Function.update_apply, hTl, hl]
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
        List.map_nil, List.zip_cons_cons, List.zip_nil_left, Component.env, Arch.pt, Index.eval,
        List.sum_nil, add_zero, List.drop_zero, List.lookup_cons, par, port, elem,
        List.getD_cons_zero, List.getD_cons_succ, Option.getD_some, List.lookup_nil,
        String.reduceBEq]
      rw [htab1, hxb1, List.take_of_length_le (le_of_eq hxbl)])
  simp only [List.zip_cons_cons, List.zip_nil_left, updAll, List.foldl_cons, List.foldl_nil] at e2 f2
  obtain ⟨e3, f3⟩ := select_own_eq C A kA a s h3 f2
  obtain ⟨e4, f4⟩ := select_own_eq C A kA a s h4 f3
  refine ⟨_, ?_, f4, ?_, ?_⟩
  · simp only [keyHead, Node.runAll_cons, Node.runAll_nil]
    rw [e1, pure_bind, e2, pure_bind, e3, pure_bind, e4, pure_bind]
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
    simp only [hF1, updR0', Function.update_apply, c1, c2, c3, c4, c5, c6, if_false]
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
/-- **The end of `key`**: `al` gets `Kn` or `zw` by `vok`. -/
theorem run_keyEnd (env : String → ℕ) (F : String → List ℕ) (hF : KFits C F) (v : ℕ)
    (hv : F "r.vok" = [v]) :
    ∃ G, Node.runAll (rcircuit C A kA a) kA HB keyEnd env (Eg C F ++ s.prefixed ap) =
        pure (Eg C G ++ s.prefixed ap) ∧ KFits C G ∧ (∀ c, c ≠ "r.al" → G c = F c) ∧
      G "r.al" = if v ≠ 0 then F "r.Kn" else F "r.zw" := by
  have hs := safe_keyEnd C kA env
  simp only [keyEnd, SafeAll] at hs
  obtain ⟨h1, -⟩ := hs
  obtain ⟨e1, f1⟩ := select_own_eq C A kA a s h1 hF
  refine ⟨_, ?_, f1, ?_, ?_⟩
  · simp only [keyEnd, Node.runAll_cons, Node.runAll_nil]
    rw [e1, pure_bind]
  · intro c hc
    simp only [updR0']
    simp [Function.update_apply, hc]
  · have hal : (F "r.al").length = 1 := kf_len C hF (ob_al C)
    have hKn : (F "r.Kn").length = 1 := kf_len C hF (ob_Kn C)
    have hzw : (F "r.zw").length = 1 := kf_len C hF (ob_zw C)
    simp only [selR, updR0', Index.eval, Size.eval, List.map_nil, List.sum_nil, add_zero,
      List.drop_zero]
    by_cases hv0 : v = 0 <;>
      simp [Function.update_apply, hv, hv0, List.take_of_length_le, hKn, hzw, hal,
        List.drop_eq_nil_of_le, Size.eval]

end AdvancedCryptography.ExpLUT.Red.Oracle

end
