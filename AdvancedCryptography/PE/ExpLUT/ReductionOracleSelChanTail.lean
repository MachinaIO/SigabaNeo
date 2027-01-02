import PE.ExpLUT.ReductionOracleSelChanHead

/-!
# The selection channel: the tail

`run_tail`: the bits of `mpk2` go to `ans`; when `go` is set, `mpk2`, `ct2`, `Z2`, `xb2` replace
`mpk`, `ct`, `Zm`, `xb`; `sel ← sel ∨ go`; `al ← if go then Mn else zw`.
-/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Cslib Arch Dim

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (env : String → ℕ) (s : Store)

local notation "cv" x => Size.const (Consts.oenv C x)

/-- **One `Mux`** on own buffers: `b ← if go then a else b`. -/
theorem run_mux (F : String → List ℕ) (n w : Size) (x y : String) (gv : ℕ)
    (hx : x ∈ ownNames C) (hy : y ∈ ownNames C) (hgv : gv < 2) (hgo : F "r.go" = [gv])
    (hxl : (F x).length = n.eval kA env) (hyl : (F y).length = n.eval kA env)
    (hxw : ∀ v ∈ F x, v < 2 ^ w.eval kA env) (hyw : ∀ v ∈ F y, v < 2 ^ w.eval kA env)
    (hW : ownW C y = w.eval kA env) :
    Node.run (rcircuit C A kA a) kA HB
        (.call ⟨SigabaNeo.Circuit.Ops.Mux, Ops.Mux.tm⟩ [n, w] [fr "r.go", fr x, fr y] [fr y]) env
        (Eg C F ++ s.prefixed ap) =
      pure (Eg C (Function.update F y (if gv != 0 then F x else F y)) ++ s.prefixed ap) := by
  have hg := (mem_own_s C) "r.go" (by simp)
  rw [run_call_own C A kA a _ _ _ _ env F s rfl rfl]
  rotate_left
  · simp only [SigabaNeo.Circuit.Ops.Mux, SigabaNeo.Circuit.Ops.pt, List.zip_cons_cons, List.zip_nil_left,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Component.env, Size.eval,
      List.map_cons, List.map_nil, List.lookup, String.reduceBEq, Option.getD_some, fr_idx,
      fr_buf, zero_add, hgo, List.length_singleton]
    exact ⟨⟨hg, le_rfl⟩, ⟨hx, le_of_eq hxl.symm⟩, ⟨hy, le_of_eq hyl.symm⟩⟩
  · simp only [SigabaNeo.Circuit.Ops.Mux, SigabaNeo.Circuit.Ops.pt, rdIns, List.zip_cons_cons,
      List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Component.env, Size.eval, List.map_cons, List.map_nil, List.lookup, String.reduceBEq,
      Option.getD_some, fr_idx, fr_buf, List.drop_zero, hgo, List.take_succ_cons, List.take_zero,
      List.mem_singleton]
    exact ⟨by omega, fun v hv => hxw v (List.mem_of_mem_take hv),
      fun v hv => hyw v (List.mem_of_mem_take hv)⟩
  · rfl
  · intro cs
    simp only [SigabaNeo.Circuit.Ops.Mux, SigabaNeo.Circuit.Ops.pt, rdIns, List.zip_cons_cons,
      List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Component.env, Size.eval, List.map_cons, List.map_nil, List.lookup, String.reduceBEq,
      Option.getD_some, fr_idx, fr_buf, List.drop_zero, hgo, List.take_succ_cons, List.take_zero,
      List.length_cons, List.length_nil, true_and, zero_add, SigabaNeo.Circuit.Ops.elem,
      SigabaNeo.Circuit.Ops.port, SigabaNeo.Circuit.Ops.par, List.getD_cons_zero, List.getD_cons_succ,
      List.headD_cons, List.take_of_length_le (le_of_eq hxl), List.take_of_length_le (le_of_eq hyl)]
    refine ⟨hy, ?_, ?_⟩
    · split <;> simp [SigabaNeo.Circuit.Ops.fit, hyl]
    · rw [hW]
      split
      · exact all_fit (Nat.two_pow_pos _) hxw
      · exact all_fit (Nat.two_pow_pos _) hyw
  rw [show ({ component := SigabaNeo.Circuit.Ops.Mux, impl := Ops.Mux.tm } : Op).component.randAt
    ([n, w].map (fun x => Size.eval kA env x)) = 0 from rfl, HB_coins_zero, pure_bind]
  simp only [SigabaNeo.Circuit.Ops.Mux, SigabaNeo.Circuit.Ops.pt, rdIns, List.zip_cons_cons,
    List.zip_nil_left, Component.env, Size.eval, List.map_cons, List.map_nil, List.lookup,
    String.reduceBEq, Option.getD_some, fr_idx, fr_buf, List.drop_zero, hgo, List.take_succ_cons,
    List.take_zero, SigabaNeo.Circuit.Ops.elem, SigabaNeo.Circuit.Ops.port, SigabaNeo.Circuit.Ops.par,
    List.getD_cons_zero, List.getD_cons_succ, List.headD_cons,
    List.take_of_length_le (le_of_eq hxl), List.take_of_length_le (le_of_eq hyl), updAll,
    List.foldl_cons, List.foldl_nil]
  have e : ∀ v, (F v).length = n.eval kA env → SigabaNeo.Circuit.Ops.fit (n.eval kA env) (F v) = F v :=
    fun v hv => fitA_len hv
  rw [updR_full kA env F y _ (by split <;> simp [SigabaNeo.Circuit.Ops.fit, hyl])]
  congr 3
  split <;> simp only [e x hxl, e y hyl]

/-- **`Or`** on own bits: `d ← x ∨ y`. -/
theorem run_or (F : String → List ℕ) (x y d : String) (u v : ℕ) (hx : x ∈ ownNames C)
    (hy : y ∈ ownNames C) (hd : d ∈ ownNames C) (hxv : F x = [u]) (hyv : F y = [v]) (hu : u < 2)
    (hv : v < 2) (hdl : (F d).length = 1) (hdw : 1 ≤ ownW C d) :
    Node.run (rcircuit C A kA a) kA HB
        (.call ⟨SigabaNeo.Circuit.Ops.Or, Ops.Or.tm⟩ [] [fr x, fr y] [fr d]) env
        (Eg C F ++ s.prefixed ap) =
      pure (Eg C (Function.update F d [(u != 0 || v != 0).toNat]) ++ s.prefixed ap) := by
  rw [run_call_own C A kA a _ _ _ _ env F s rfl rfl]
  rotate_left
  · simp only [SigabaNeo.Circuit.Ops.Or, SigabaNeo.Circuit.Ops.pt, List.zip_cons_cons, List.zip_nil_left,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Size.eval, fr_idx,
      fr_buf, zero_add, hxv, hyv, List.length_singleton]
    exact ⟨⟨hx, le_rfl⟩, ⟨hy, le_rfl⟩⟩
  · simp only [SigabaNeo.Circuit.Ops.Or, SigabaNeo.Circuit.Ops.pt, rdIns, List.zip_cons_cons,
      List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Size.eval, fr_idx, fr_buf, List.drop_zero, hxv, hyv, List.take_succ_cons, List.take_zero,
      List.mem_singleton, List.map_cons, List.map_nil]
    exact ⟨by omega, by omega⟩
  · rfl
  · intro cs
    simp only [SigabaNeo.Circuit.Ops.Or, SigabaNeo.Circuit.Ops.pt, rdIns, List.zip_cons_cons,
      List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Size.eval, fr_idx, fr_buf, List.drop_zero, hxv, hyv, List.take_succ_cons, List.take_zero,
      List.mem_singleton, List.length_cons, List.length_nil, true_and, zero_add, hdl,
      List.length_singleton]
    refine ⟨hd, le_rfl, ?_⟩
    exact lt_of_le_of_lt (Bool.toNat_le _)
      (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hdw))
  rw [show ({ component := SigabaNeo.Circuit.Ops.Or, impl := Ops.Or.tm } : Op).component.randAt
    (List.map (fun x => Size.eval kA env x) []) = 0 from rfl, HB_coins_zero, pure_bind]
  simp only [SigabaNeo.Circuit.Ops.Or, SigabaNeo.Circuit.Ops.pt, rdIns, List.zip_cons_cons,
    List.zip_nil_left, Size.eval, fr_idx, fr_buf, List.drop_zero, hxv, hyv,
    List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, updAll, List.foldl_cons,
    List.foldl_nil, SigabaNeo.Circuit.Ops.elem, SigabaNeo.Circuit.Ops.port, List.getD_cons_zero,
    List.getD_cons_succ, List.headD_cons]
  rw [updR_full kA env F d _ (by rw [hdl]; rfl)]

/-- **A select** on own buffers of one element: `d ← if c then x else y`. -/
theorem run_select (F : String → List ℕ) (d c x y : String) (gv : ℕ) (hd : d ∈ ownNames C)
    (hc : c ∈ ownNames C) (hx : x ∈ ownNames C) (hy : y ∈ ownNames C) (hcv : F c = [gv])
    (hxl : (F x).length = 1) (hyl : (F y).length = 1) (hdl : (F d).length = 1)
    (hxw : ∀ v ∈ F x, v < 2 ^ ownW C d) (hyw : ∀ v ∈ F y, v < 2 ^ ownW C d) :
    Node.run (rcircuit C A kA a) kA HB (.select (fr d) (fr c) (fr x) (fr y)) env
        (Eg C F ++ s.prefixed ap) =
      pure (Eg C (Function.update F d (if gv ≠ 0 then F x else F y)) ++ s.prefixed ap) := by
  simp only [Node.run]
  rw [readRef_Eg C kA F _ env (fr c) 1 hc (by simp [fr_idx, hcv]), pure_bind]
  simp only [fr_idx, fr_buf, List.drop_zero, hcv, List.take_succ_cons, List.take_zero,
    List.headD_cons]
  by_cases hg : gv ≠ 0
  · simp only [hg, ne_eq, not_false_eq_true, ite_true]
    rw [readRef_Eg C kA F _ env (fr x) 1 hx (by simp [fr_idx, hxl]), pure_bind,
      writeRef_rg C A kA a kA F s env (fr d) _ hd (by simp [fr_idx, hdl, hxl])
        (fun v hv => hxw v (by simpa [fr_idx] using List.mem_of_mem_take hv))]
    simp only [fr_idx, fr_buf, List.drop_zero, List.take_of_length_le (le_of_eq hxl)]
    rw [updR_full kA env F d _ (by rw [hdl, hxl])]
  · simp only [hg, ne_eq, ite_false]
    rw [readRef_Eg C kA F _ env (fr y) 1 hy (by simp [fr_idx, hyl]), pure_bind,
      writeRef_rg C A kA a kA F s env (fr d) _ hd (by simp [fr_idx, hdl, hyl])
        (fun v hv => hyw v (by simpa [fr_idx] using List.mem_of_mem_take hv))]
    simp only [fr_idx, fr_buf, List.drop_zero, List.take_of_length_le (le_of_eq hyl)]
    rw [updR_full kA env F d _ (by rw [hdl, hyl])]

theorem PNK_le_Lans : C.oenv "P" * C.oenv "N" * C.oenv "K" ≤ C.Lans := by
  rw [Consts.Lans, oenv_Lans, oenv_Lsk, oenv_Lmpk, oenv_RB]
  have : C.oenv "P" * C.oenv "N" * C.oenv "K" = C.oenv "P" * (C.oenv "N" * C.oenv "K") := by ring
  omega

/-- **`Unpack`** of `y` into `x`. -/
theorem run_unpack (F : String → List ℕ) (n w : Size) (y x : String) (hy : y ∈ ownNames C)
    (hx : x ∈ ownNames C) (hl : (F y).length = n.eval kA env)
    (hw : ∀ v ∈ F y, v < 2 ^ w.eval kA env) (hle : n.eval kA env * w.eval kA env ≤ (F x).length)
    (hxw : ownW C x = 1) :
    Node.run (rcircuit C A kA a) kA HB (.call ⟨Unpack, Unpack.payloadTM⟩ [n, w] [fr y] [fr x])
        env (Eg C F ++ s.prefixed ap) =
      pure (Eg C (Function.update F x
        (fit (n.eval kA env * w.eval kA env) (bitsToNats (unchunk (w.eval kA env) (F y)))
          ++ (F x).drop (n.eval kA env * w.eval kA env))) ++ s.prefixed ap) := by
  rw [run_call_own C A kA a _ _ _ _ env F s rfl rfl]
  rotate_left
  · simp only [Unpack, pt, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Component.env, Size.eval, List.map_cons,
      List.map_nil, List.lookup, String.reduceBEq, Option.getD_some, fr_idx, fr_buf, zero_add,
      List.zip_cons_cons]
    exact ⟨hy, le_of_eq hl.symm⟩
  · simp only [Unpack, pt, rdIns, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Component.env, Size.eval, List.map_cons,
      List.map_nil, List.lookup, String.reduceBEq, Option.getD_some, fr_idx, fr_buf,
      List.drop_zero, List.take_of_length_le (le_of_eq hl)]
    exact hw
  · rfl
  · intro cs
    simp only [Unpack, pt, rdIns, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Component.env, Size.eval, List.map_cons,
      List.map_nil, List.lookup, String.reduceBEq, Option.getD_some, fr_idx, fr_buf,
      List.drop_zero, List.take_of_length_le (le_of_eq hl), par, port, List.getD_cons_zero,
      List.getD_cons_succ, List.length_cons, List.length_nil, true_and, zero_add]
    refine ⟨hx, by rw [length_fit]; exact hle, ?_⟩
    rw [hxw]
    exact all_fit (by norm_num) (lt_bitsToNats _)
  rw [show ({ component := Unpack, impl := Unpack.payloadTM } : Op).component.randAt
    ([n, w].map (fun x => Size.eval kA env x)) = 0 from rfl, HB_coins_zero, pure_bind]
  simp only [Unpack, pt, rdIns, List.zip_cons_cons, List.zip_nil_left, Component.env, Size.eval,
    List.map_cons, List.map_nil, List.lookup, String.reduceBEq, Option.getD_some, fr_idx, fr_buf,
    List.drop_zero, List.take_of_length_le (le_of_eq hl), par, port, List.getD_cons_zero,
    List.getD_cons_succ, updAll, List.foldl_cons, List.foldl_nil]
  simp only [updR, fr_idx, fr_buf, List.take_zero, List.nil_append, length_fit, zero_add]

/-- The contents after the tail. -/
def tailF (H : String → List ℕ) (gv sv : ℕ) : String → List ℕ :=
  let PNK := C.oenv "P" * C.oenv "N" * C.oenv "K"
  let H1 := Function.update H "r.ans"
    (fit PNK (bitsToNats (unchunk (C.oenv "K") (H "r.mpk2"))) ++ (H "r.ans").drop PNK)
  let H2 := Function.update H1 "r.mpk" (if gv != 0 then H1 "r.mpk2" else H1 "r.mpk")
  let H3 := Function.update H2 "r.ct" (if gv != 0 then H2 "r.ct2" else H2 "r.ct")
  let H4 := Function.update H3 "r.Zm" (if gv != 0 then H3 "r.Z2" else H3 "r.Zm")
  let H5 := Function.update H4 "r.xb" (if gv != 0 then H4 "r.xb2" else H4 "r.xb")
  let H6 := Function.update H5 "r.sel" [(sv != 0 || gv != 0).toNat]
  Function.update H6 "r.al" (if gv ≠ 0 then H6 "r.Mn" else H6 "r.zw")

/-- **The tail of `sel`**. -/
theorem run_tail (H : String → List ℕ) (gv sv : ℕ) (hgv : gv < 2) (hsv : sv < 2)
    (hgo : H "r.go" = [gv]) (hsel : H "r.sel" = [sv])
    (hlen : ∀ b ∈ ownNames C, (H b).length = ownL C b)
    (wmpk2 : ∀ v ∈ H "r.mpk2", v < 2 ^ C.oenv "K") (wmpk : ∀ v ∈ H "r.mpk", v < 2 ^ C.oenv "K")
    (wct2 : ∀ v ∈ H "r.ct2", v < 2 ^ C.oenv "K") (wct : ∀ v ∈ H "r.ct", v < 2 ^ C.oenv "K")
    (wZ2 : ∀ v ∈ H "r.Z2", v < 2 ^ C.oenv "K") (wZm : ∀ v ∈ H "r.Zm", v < 2 ^ C.oenv "K")
    (wxb2 : ∀ v ∈ H "r.xb2", v < 2 ^ 8) (wxb : ∀ v ∈ H "r.xb", v < 2 ^ 8)
    (wMn : ∀ v ∈ H "r.Mn", v < 2 ^ C.W) (wzw : ∀ v ∈ H "r.zw", v < 2 ^ C.W) :
    Node.run (rcircuit C A kA a) kA HB (.seq (selTail C)) env (Eg C H ++ s.prefixed ap) =
      pure (Eg C (tailF C H gv sv) ++ s.prefixed ap) := by
  have m := mem_own_s C
  have L : ∀ b, b ∈ ownNames C → (H b).length = ownL C b := hlen
  rw [selTail_eq]
  simp only [Node.run_seq, Node.runAll_cons, Node.runAll_nil]
  rw [run_unpack C A kA a env s H (.mul (cv "P") (cv "N")) (cv "K") "r.mpk2" "r.ans"
    (m _ (by simp)) (m _ (by simp)) (by rw [L _ (m _ (by simp)), sL_mpk2]; rfl) wmpk2
    (by rw [L _ (m _ (by simp)), ownL_ans]; exact PNK_le_Lans C) (ownW_ans C), pure_bind]
  simp only [Size.eval]
  set H1 := Function.update H "r.ans"
    (fit (C.oenv "P" * C.oenv "N" * C.oenv "K") (bitsToNats (unchunk (C.oenv "K") (H "r.mpk2")))
      ++ (H "r.ans").drop (C.oenv "P" * C.oenv "N" * C.oenv "K")) with hH1
  have e1 : ∀ b, b ≠ "r.ans" → H1 b = H b := fun b hb => by rw [hH1, Function.update_of_ne hb]
  rw [run_mux C A kA a env s H1 (.mul (cv "P") (cv "N")) (cv "K") "r.mpk2" "r.mpk" gv
    (m _ (by simp)) (m _ (by simp)) hgv (by rw [e1 _ (by decide), hgo])
    (by rw [e1 _ (by decide), L _ (m _ (by simp)), sL_mpk2]; rfl)
    (by rw [e1 _ (by decide), L _ (m _ (by simp)), sL_mpk]; rfl)
    (by rw [e1 _ (by decide)]; exact wmpk2) (by rw [e1 _ (by decide)]; exact wmpk)
    (by rw [sW_mpk]; rfl), pure_bind]
  set H2 := Function.update H1 "r.mpk" (if gv != 0 then H1 "r.mpk2" else H1 "r.mpk") with hH2
  have e2 : ∀ b, b ≠ "r.ans" → b ≠ "r.mpk" → H2 b = H b := fun b hb hb' => by
    rw [hH2, Function.update_of_ne hb', e1 _ hb]
  rw [run_mux C A kA a env s H2 (.mul (cv "Cc") (cv "N")) (cv "K") "r.ct2" "r.ct" gv
    (m _ (by simp)) (m _ (by simp)) hgv (by rw [e2 _ (by decide) (by decide), hgo])
    (by rw [e2 _ (by decide) (by decide), L _ (m _ (by simp)), sL_ct2]; rfl)
    (by rw [e2 _ (by decide) (by decide), L _ (m _ (by simp)), sL_ct]; rfl)
    (by rw [e2 _ (by decide) (by decide)]; exact wct2)
    (by rw [e2 _ (by decide) (by decide)]; exact wct)
    (by rw [sW_ct]; rfl), pure_bind]
  set H3 := Function.update H2 "r.ct" (if gv != 0 then H2 "r.ct2" else H2 "r.ct") with hH3
  have e3 : ∀ b, b ≠ "r.ans" → b ≠ "r.mpk" → b ≠ "r.ct" → H3 b = H b := fun b h1 h2 h3 => by
    rw [hH3, Function.update_of_ne h3, e2 _ h1 h2]
  rw [run_mux C A kA a env s H3 (.mul (.mul (cv "nP") (cv "mb")) (cv "N")) (cv "K") "r.Z2" "r.Zm"
    gv (m _ (by simp)) (m _ (by simp)) hgv (by rw [e3 _ (by decide) (by decide) (by decide), hgo])
    (by rw [e3 _ (by decide) (by decide) (by decide), L _ (m _ (by simp)), sL_Z2]; rfl)
    (by rw [e3 _ (by decide) (by decide) (by decide), L _ (m _ (by simp)), sL_Zm]; rfl)
    (by rw [e3 _ (by decide) (by decide) (by decide)]; exact wZ2)
    (by rw [e3 _ (by decide) (by decide) (by decide)]; exact wZm)
    (by rw [sW_Zm]; rfl), pure_bind]
  set H4 := Function.update H3 "r.Zm" (if gv != 0 then H3 "r.Z2" else H3 "r.Zm") with hH4
  have e4 : ∀ b, b ≠ "r.ans" → b ≠ "r.mpk" → b ≠ "r.ct" → b ≠ "r.Zm" → H4 b = H b :=
    fun b h1 h2 h3 h4 => by rw [hH4, Function.update_of_ne h4, e3 _ h1 h2 h3]
  rw [run_mux C A kA a env s H4 (cv "kk") (.const 8) "r.xb2" "r.xb"
    gv (m _ (by simp)) (m _ (by simp)) hgv
    (by rw [e4 _ (by decide) (by decide) (by decide) (by decide), hgo])
    (by rw [e4 _ (by decide) (by decide) (by decide) (by decide), L _ (m _ (by simp)), sL_xb2]; rfl)
    (by rw [e4 _ (by decide) (by decide) (by decide) (by decide), L _ (m _ (by simp)), sL_xb]; rfl)
    (by rw [e4 _ (by decide) (by decide) (by decide) (by decide)]; exact wxb2)
    (by rw [e4 _ (by decide) (by decide) (by decide) (by decide)]; exact wxb)
    (by rw [sW_xb]; rfl), pure_bind]
  set H5 := Function.update H4 "r.xb" (if gv != 0 then H4 "r.xb2" else H4 "r.xb") with hH5
  have e5 : ∀ b, b ≠ "r.ans" → b ≠ "r.mpk" → b ≠ "r.ct" → b ≠ "r.Zm" → b ≠ "r.xb" →
      H5 b = H b :=
    fun b h1 h2 h3 h4 h5 => by rw [hH5, Function.update_of_ne h5, e4 _ h1 h2 h3 h4]
  have e5' : ∀ b, b ∈ ["r.go", "r.sel", "r.Mn", "r.zw", "r.al"] → H5 b = H b := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      exact e5 _ (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [run_or C A kA a env s H5 "r.sel" "r.go" "r.sel" sv gv (m _ (by simp)) (m _ (by simp))
    (m _ (by simp)) (by rw [e5' _ (by simp), hsel]) (by rw [e5' _ (by simp), hgo]) hsv hgv
    (by rw [e5' _ (by simp), hsel]; rfl) (by rw [sW_sel]; exact le_rfl), pure_bind]
  set H6 := Function.update H5 "r.sel" [(sv != 0 || gv != 0).toNat] with hH6
  have e6 : ∀ b, b ∈ ["r.go", "r.Mn", "r.zw", "r.al"] → H6 b = H b := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;>
      (rw [hH6, Function.update_of_ne (by decide)]; exact e5' _ (by simp))
  rw [run_select C A kA a env s H6 "r.al" "r.go" "r.Mn" "r.zw" gv (m _ (by simp)) (m _ (by simp))
    (m _ (by simp)) (m _ (by simp)) (by rw [e6 _ (by simp), hgo])
    (by rw [e6 _ (by simp), L _ (m _ (by simp)), sL_Mn]; rfl)
    (by rw [e6 _ (by simp), L _ (m _ (by simp)), sL_zw]; rfl)
    (by rw [e6 _ (by simp), L _ (m _ (by simp)), ownL_al])
    (by rw [e6 _ (by simp), ownW_al]; exact wMn)
    (by rw [e6 _ (by simp), ownW_al]; exact wzw), pure_bind]
  rfl

end AdvancedCryptography.ExpLUT.Red.Oracle

end
