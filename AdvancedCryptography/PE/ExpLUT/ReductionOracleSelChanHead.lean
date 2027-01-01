import PE.ExpLUT.ReductionOracleSelChanDecode
import PE.ExpLUT.ReductionOracleRead

/-!
# The selection channel: the nodes and the head

`selHead_eq`, `selTail_eq`: the head and the tail of `sel` (by `rfl`); `ownNode_sel`: the body is
the head, the middle and the tail. `run_head`: `DecodeAttr` and `AndNot` write `ok` (whether the
query word has `8 κ` bits), the bytes `xb2` of the word and `go = ok ∧ ¬ sel`.
-/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Cslib Arch Dim

variable (C : Consts)

local notation "cv" x => Size.const (Consts.oenv C x)

theorem selHead_eq : selHead C =
    [.call ⟨DecodeAttr, DecodeAttr.tm⟩ [cv "kk", cv "L", cv "Wq"]
      [fr "r.q", fr "r.ql"] [fr "r.ok", fr "r.xb2"],
     .call ⟨SigabaNeo.Circuit.Ops.AndNot, Ops.AndNot.tm⟩ [] [fr "r.ok", fr "r.sel"] [fr "r.go"]] := by
  rfl

theorem selTail_eq : selTail C =
    [.call ⟨Unpack, Unpack.payloadTM⟩ [.mul (cv "P") (cv "N"), cv "K"] [fr "r.mpk2"] [fr "r.ans"],
     .call ⟨SigabaNeo.Circuit.Ops.Mux, Ops.Mux.tm⟩ [.mul (cv "P") (cv "N"), cv "K"]
       [fr "r.go", fr "r.mpk2", fr "r.mpk"] [fr "r.mpk"],
     .call ⟨SigabaNeo.Circuit.Ops.Mux, Ops.Mux.tm⟩ [.mul (cv "Cc") (cv "N"), cv "K"]
       [fr "r.go", fr "r.ct2", fr "r.ct"] [fr "r.ct"],
     .call ⟨SigabaNeo.Circuit.Ops.Mux, Ops.Mux.tm⟩ [.mul (.mul (cv "nP") (cv "mb")) (cv "N"), cv "K"]
       [fr "r.go", fr "r.Z2", fr "r.Zm"] [fr "r.Zm"],
     .call ⟨SigabaNeo.Circuit.Ops.Mux, Ops.Mux.tm⟩ [cv "kk", .const 8]
       [fr "r.go", fr "r.xb2", fr "r.xb"] [fr "r.xb"],
     .call ⟨SigabaNeo.Circuit.Ops.Or, Ops.Or.tm⟩ [] [fr "r.sel", fr "r.go"] [fr "r.sel"],
     .select (fr "r.al") (fr "r.go") (fr "r.Mn") (fr "r.zw")] := by
  rfl

theorem ownNode_sel : ownNode C "sel" = .seq (selHead C ++ selMid C ++ selTail C) := by
  have e : ownNode C "sel" = .seq (selNodes C) := rfl
  rw [e, selHead, selMid, selTail, List.append_assoc,
    show List.drop 24 (selNodes C) = List.drop 22 (List.drop 2 (selNodes C)) by rw [List.drop_drop],
    List.take_append_drop, List.take_append_drop]

theorem mem_own_s : ∀ x ∈ ["r.ok", "r.xb2", "r.go", "r.sel", "r.mpk2", "r.ct2", "r.Z2", "r.mpk",
    "r.ct", "r.Zm", "r.xb", "r.ans", "r.al", "r.Mn", "r.zw", "r.q", "r.ql", "r.Z", "r.l"],
    x ∈ ownNames C := by
  rw [ownNames_eq]; decide +kernel

theorem fr_idx (b : String) (κ : ℕ) (env : String → ℕ) : (fr b).idx.eval κ env = 0 := by
  simp [fr, Index.eval]

/-- The value of `ok`. -/
def okV (κ : ℕ) (w : List Bool) : ℕ := (decide (w.length = 8 * κ)).toNat

/-- The value of `go`. -/
def goV (κ : ℕ) (w : List Bool) (sv : ℕ) : ℕ := (okV κ w != 0 && !(sv != 0)).toNat

/-- The contents after the head. -/
def headF (F : String → List ℕ) (w : List Bool) (sv : ℕ) : String → List ℕ :=
  Function.update (Function.update (Function.update F "r.ok" [okV C.κ w]) "r.xb2"
    (bytesOf C.κ w)) "r.go" [goV C.κ w sv]

@[simp] theorem fr_buf (b : String) : (fr b).buf = b := rfl

theorem fitA_len {n : ℕ} {xs : List ℕ} (h : xs.length = n) : fit n xs = xs := by
  simp [fit, ← h]

theorem fitA_app (n : ℕ) (xs : List ℕ) (h : xs.length ≤ n) :
    fit n xs = xs ++ List.replicate (n - xs.length) 0 := by
  simp only [fit, List.take_append, List.take_of_length_le h, List.take_replicate]
  congr 2
  omega

theorem natsToBits_bitsToNats' (w : List Bool) : natsToBits (bitsToNats w) = w := by
  simp [natsToBits, bitsToNats, Function.comp_def]

theorem queryWord_query (w : List Bool) (hw : w.length ≤ C.L) (hL : C.L < 2 ^ C.W) :
    queryWord C.L ((fit C.L (bitsToNats w)).take C.L) (w.length % 2 ^ C.W) = w := by
  have hf : (fit C.L (bitsToNats w)).length = C.L := by simp [fit]
  rw [List.take_of_length_le (le_of_eq hf), Nat.mod_eq_of_lt (lt_of_le_of_lt hw hL), queryWord,
    fitA_len hf, fitA_app _ _ (by simp [bitsToNats]; exact hw)]
  simp only [natsToBits, List.map_append]
  rw [← natsToBits, natsToBits_bitsToNats']
  simp

/-- **The head of `sel`**. -/
theorem run_head (A : Implementation) (kA : ℕ) (a : Algorithm) (env : String → ℕ) (s : Store)
    (F : String → List ℕ) (w : List Bool) (sv : ℕ) (hw : w.length ≤ C.L) (hWE : WideEnough C)
    (hq : F "r.q" = fit C.L (bitsToNats w)) (hql : F "r.ql" = [w.length % 2 ^ C.W])
    (hok : (F "r.ok").length = 1) (hxb : (F "r.xb2").length = C.κ) (hgo : (F "r.go").length = 1)
    (hsel : F "r.sel" = [sv]) (hsv : sv < 2) :
    Node.run (rcircuit C A kA a) kA HB (.seq (selHead C)) env (Eg C F ++ s.prefixed ap) =
      pure (Eg C (headF C F w sv) ++ s.prefixed ap) := by
  have hL : C.L < 2 ^ C.W := by unfold WideEnough at hWE; omega
  have m := mem_own_s C
  rw [selHead_eq]
  simp only [Node.run_seq, Node.runAll_cons, Node.runAll_nil]
  rw [run_call_own C A kA a _ _ _ _ env F s rfl rfl]
  rotate_left
  · simp only [DecodeAttr, pt, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Component.env, Size.eval, List.map_cons,
      List.map_nil, List.lookup, List.zip_cons_cons, String.reduceBEq, Option.getD_some, fr_idx, fr_buf,
      oenv_L, zero_add]
    exact ⟨⟨m _ (by simp), by rw [hq]; simp [fit]⟩, ⟨m _ (by simp), by rw [hql]; simp⟩⟩
  · simp only [DecodeAttr, pt, rdIns, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Component.env, Size.eval, List.map_cons,
      List.map_nil, List.lookup, List.zip_cons_cons, String.reduceBEq, Option.getD_some, fr_idx, fr_buf,
      oenv_L, oenv_Wq, List.drop_zero, hq, hql]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · exact all_fit (by norm_num) (lt_bitsToNats w) x (List.mem_of_mem_take hx)
    · simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hx
      rw [hx]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · rfl
  · intro cs
    simp only [DecodeAttr, pt, rdIns, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Component.env, Size.eval, List.map_cons,
      List.map_nil, List.lookup, List.zip_cons_cons, String.reduceBEq, Option.getD_some, fr_idx, fr_buf,
      oenv_L, oenv_Wq, oenv_kk, List.drop_zero, hq, hql, par, port, elem, List.getD_cons_zero,
      List.getD_cons_succ, List.headD_cons, List.take_succ_cons, List.take_zero,
      queryWord_query C w hw hL, List.length_cons, List.length_nil, true_and, zero_add]
    refine ⟨⟨m _ (by simp), by rw [hok], ?_⟩,
      ⟨m _ (by simp), by rw [hxb, length_bytesOf], fun y hy => ?_⟩⟩
    · rw [sW_ok, Size.eval]
      exact lt_of_le_of_lt (Bool.toNat_le _) (by norm_num)
    · rw [sW_xb2, Size.eval]; exact lt_bytesOf _ _ y hy
  have hmean : DecodeAttr.meaning ([cv "kk", cv "L", cv "Wq"].map (·.eval kA env))
      (rdIns kA env F ⟨DecodeAttr, DecodeAttr.tm⟩ [cv "kk", cv "L", cv "Wq"] [fr "r.q", fr "r.ql"])
      [] = [[okV C.κ w], bytesOf C.κ w] := by
    simp only [DecodeAttr, pt, rdIns, List.zip_cons_cons, List.zip_nil_left, Component.env, Size.eval,
      List.map_cons, List.map_nil, List.lookup, String.reduceBEq, Option.getD_some, fr_idx,
      fr_buf, oenv_L, oenv_Wq, oenv_kk, List.drop_zero, hq, hql, par, port, elem,
      List.getD_cons_zero, List.getD_cons_succ, List.headD_cons, List.take_succ_cons,
      List.take_zero, queryWord_query C w hw hL, okV]
  rw [show ({ component := DecodeAttr, impl := DecodeAttr.tm } : Op).component.randAt
    ([cv "kk", cv "L", cv "Wq"].map (·.eval kA env)) = 0 from rfl, HB_coins_zero, pure_bind]
  erw [hmean]
  simp only [updAll, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil]
  rw [updR_full kA env F "r.ok" _ (by rw [hok]; rfl),
    updR_full kA env _ "r.xb2" _ (by
      rw [Function.update_of_ne (by decide), hxb, length_bytesOf])]
  set F1 := Function.update (Function.update F "r.ok" [okV C.κ w]) "r.xb2" (bytesOf C.κ w)
    with hF1
  have h1ok : F1 "r.ok" = [okV C.κ w] := by simp [hF1]
  have h1sel : F1 "r.sel" = [sv] := by simp [hF1, hsel]
  have h1go : (F1 "r.go").length = 1 := by simp [hF1, hgo]
  rw [pure_bind, run_call_own C A kA a _ _ _ _ env F1 s rfl rfl]
  rotate_left
  · simp only [SigabaNeo.Circuit.Ops.AndNot, SigabaNeo.Circuit.Ops.pt, List.zip_cons_cons, List.zip_nil_left,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Size.eval, fr_idx,
      fr_buf, zero_add, h1ok, h1sel, List.length_singleton]
    exact ⟨⟨m _ (by simp), le_rfl⟩, ⟨m _ (by simp), le_rfl⟩⟩
  · simp only [SigabaNeo.Circuit.Ops.AndNot, SigabaNeo.Circuit.Ops.pt, rdIns, List.zip_cons_cons,
      List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Size.eval, fr_idx, fr_buf, List.drop_zero, h1ok, h1sel, List.take_succ_cons, List.take_zero,
      List.mem_singleton, List.map_cons, List.map_nil]
    exact ⟨lt_of_le_of_lt (Bool.toNat_le _) (by norm_num), by omega⟩
  · rfl
  · intro cs
    simp only [SigabaNeo.Circuit.Ops.AndNot, SigabaNeo.Circuit.Ops.pt, rdIns, List.zip_cons_cons,
      List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Size.eval, fr_idx, fr_buf, List.drop_zero, h1ok, h1sel, List.take_succ_cons, List.take_zero,
      List.mem_singleton, List.length_cons, List.length_nil, true_and, zero_add, h1go,
      List.length_singleton]
    refine ⟨m _ (by simp), le_rfl, ?_⟩
    rw [sW_go, Size.eval]
    exact lt_of_le_of_lt (Bool.toNat_le _) (by norm_num)
  rw [show ({ component := SigabaNeo.Circuit.Ops.AndNot, impl := Ops.AndNot.tm } : Op).component.randAt
    (List.map (fun x => Size.eval kA env x) []) = 0 from rfl, HB_coins_zero, pure_bind]
  simp only [SigabaNeo.Circuit.Ops.AndNot, SigabaNeo.Circuit.Ops.pt, rdIns, List.zip_cons_cons,
    List.zip_nil_left, Size.eval, fr_idx, fr_buf, List.drop_zero, h1ok, h1sel,
    List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, updAll, List.foldl_cons,
    List.foldl_nil, bind_pure]
  rw [updR_full kA env F1 "r.go" _ (by rw [h1go]; rfl)]
  rfl

end AdvancedCryptography.ExpLUT.Red.Oracle

end
