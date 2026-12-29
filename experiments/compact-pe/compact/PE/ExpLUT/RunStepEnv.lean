import PE.ExpLUT.RunStepBody
import PE.ExpLUT.Spec

/-!
# Buffers and sizes for the safety proofs

The buffers of `explutCircuit S` (`bufsf_*`, by `rfl`), and the tactic `sf_arith` for the
inequalities between sizes that `Safe` produces.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit

section Buffers

variable (S : ℕ)

@[simp] theorem bufsf_sin : (explutCircuit S).buffer? "sin" = some ⟨"sin", 1, 1⟩ := rfl
@[simp] theorem bufsf_sout : (explutCircuit S).buffer? "sout" = some ⟨"sout", (.add (.add (.mul 2 "Lmpk") (.mul 2 "Lmsk")) 2), 1⟩ := rfl
@[simp] theorem bufsf_ein : (explutCircuit S).buffer? "ein" = some ⟨"ein", "Ein", 1⟩ := rfl
@[simp] theorem bufsf_eout : (explutCircuit S).buffer? "eout" = some ⟨"eout", (.add (.mul 2 "Lct") 1), 1⟩ := rfl
@[simp] theorem bufsf_kin : (explutCircuit S).buffer? "kin" = some ⟨"kin", "Kin", 1⟩ := rfl
@[simp] theorem bufsf_kout : (explutCircuit S).buffer? "kout" = some ⟨"kout", (.add (.mul 2 "Lsk") 1), 1⟩ := rfl
@[simp] theorem bufsf_din : (explutCircuit S).buffer? "din" = some ⟨"din", "Din", 1⟩ := rfl
@[simp] theorem bufsf_dout : (explutCircuit S).buffer? "dout" = some ⟨"dout", 3, 1⟩ := rfl
@[simp] theorem bufsf_xlen : (explutCircuit S).buffer? "xlen" = some ⟨"xlen", 1, "Wl"⟩ := rfl
@[simp] theorem bufsf_klen : (explutCircuit S).buffer? "klen" = some ⟨"klen", 1, "Wl"⟩ := rfl
@[simp] theorem bufsf_dlen : (explutCircuit S).buffer? "dlen" = some ⟨"dlen", 1, "Wl"⟩ := rfl
@[simp] theorem bufsf_klo : (explutCircuit S).buffer? "klo" = some ⟨"klo", 1, "Wl"⟩ := rfl
@[simp] theorem bufsf_flen : (explutCircuit S).buffer? "flen" = some ⟨"flen", 1, "Wl"⟩ := rfl
@[simp] theorem bufsf_fok : (explutCircuit S).buffer? "fok" = some ⟨"fok", 1, 1⟩ := rfl
@[simp] theorem bufsf_tok : (explutCircuit S).buffer? "tok" = some ⟨"tok", 1, 1⟩ := rfl
@[simp] theorem bufsf_vok : (explutCircuit S).buffer? "vok" = some ⟨"vok", 1, 1⟩ := rfl
@[simp] theorem bufsf_bok : (explutCircuit S).buffer? "bok" = some ⟨"bok", 1, 1⟩ := rfl
@[simp] theorem bufsf_zbit : (explutCircuit S).buffer? "zbit" = some ⟨"zbit", 1, 1⟩ := rfl
@[simp] theorem bufsf_mu : (explutCircuit S).buffer? "mu" = some ⟨"mu", 1, 1⟩ := rfl
@[simp] theorem bufsf_wM : (explutCircuit S).buffer? "wM" = some ⟨"wM", "Lmsk", 1⟩ := rfl
@[simp] theorem bufsf_wS : (explutCircuit S).buffer? "wS" = some ⟨"wS", "Lsk", 1⟩ := rfl
@[simp] theorem bufsf_wC : (explutCircuit S).buffer? "wC" = some ⟨"wC", "Lct", 1⟩ := rfl
@[simp] theorem bufsf_wT : (explutCircuit S).buffer? "wT" = some ⟨"wT", "Lt", 1⟩ := rfl
@[simp] theorem bufsf_wX : (explutCircuit S).buffer? "wX" = some ⟨"wX", "Lx", 1⟩ := rfl
@[simp] theorem bufsf_wU : (explutCircuit S).buffer? "wU" = some ⟨"wU", 1, 1⟩ := rfl
@[simp] theorem bufsf_xb : (explutCircuit S).buffer? "xb" = some ⟨"xb", .kappa, 8⟩ := rfl
@[simp] theorem bufsf_tab : (explutCircuit S).buffer? "tab" = some ⟨"tab", (.mul .kappa "W"), "b"⟩ := rfl
@[simp] theorem bufsf_mode : (explutCircuit S).buffer? "mode" = some ⟨"mode", .kappa, 1⟩ := rfl
@[simp] theorem bufsf_mpk : (explutCircuit S).buffer? "mpk" = some ⟨"mpk", (.mul "P" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_tr : (explutCircuit S).buffer? "tr" = some ⟨"tr", (.mul "Tn" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_ct : (explutCircuit S).buffer? "ct" = some ⟨"ct", (.mul "Cc" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_key : (explutCircuit S).buffer? "key" = some ⟨"key", (.mul "KC" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_one : (explutCircuit S).buffer? "one" = some ⟨"one", "N", "K"⟩ := rfl
@[simp] theorem bufsf_r1 : (explutCircuit S).buffer? "r1" = some ⟨"r1", "N", "K"⟩ := rfl
@[simp] theorem bufsf_acc : (explutCircuit S).buffer? "acc" = some ⟨"acc", "N", "K"⟩ := rfl
@[simp] theorem bufsf_e10 : (explutCircuit S).buffer? "e10" = some ⟨"e10", (.mul 2 "N"), "K"⟩ := rfl
@[simp] theorem bufsf_e01 : (explutCircuit S).buffer? "e01" = some ⟨"e01", (.mul 2 "N"), "K"⟩ := rfl
@[simp] theorem bufsf_sv : (explutCircuit S).buffer? "sv" = some ⟨"sv", (.mul 2 "N"), "K"⟩ := rfl
@[simp] theorem bufsf_sw : (explutCircuit S).buffer? "sw" = some ⟨"sw", (.mul 2 "N"), "K"⟩ := rfl
@[simp] theorem bufsf_g0 : (explutCircuit S).buffer? "g0" = some ⟨"g0", (.mul "C2" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_g1 : (explutCircuit S).buffer? "g1" = some ⟨"g1", (.mul "C2" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_x1 : (explutCircuit S).buffer? "x1" = some ⟨"x1", (.mul "C2" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_x2 : (explutCircuit S).buffer? "x2" = some ⟨"x2", (.mul "C2" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_x3 : (explutCircuit S).buffer? "x3" = some ⟨"x3", (.mul "C2" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_g2 : (explutCircuit S).buffer? "g2" = some ⟨"g2", (.mul "C2" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_ck : (explutCircuit S).buffer? "ck" = some ⟨"ck", (.mul "C2" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_ccur : (explutCircuit S).buffer? "ccur" = some ⟨"ccur", (.mul "C2" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_Acur : (explutCircuit S).buffer? "Acur" = some ⟨"Acur", (.mul "M4" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_Ak : (explutCircuit S).buffer? "Ak" = some ⟨"Ak", (.mul "M4" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_Mid : (explutCircuit S).buffer? "Mid" = some ⟨"Mid", (.mul "M4" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_Gc : (explutCircuit S).buffer? "Gc" = some ⟨"Gc", (.mul "M4" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_Cm : (explutCircuit S).buffer? "Cm" = some ⟨"Cm", (.mul "M4" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_aG : (explutCircuit S).buffer? "aG" = some ⟨"aG", (.mul "M4" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_tA : (explutCircuit S).buffer? "tA" = some ⟨"tA", (.mul "M4" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_zero : (explutCircuit S).buffer? "zero" = some ⟨"zero", (.mul (.add "M4" "W") "N"), "K"⟩ := rfl
@[simp] theorem bufsf_VA : (explutCircuit S).buffer? "VA" = some ⟨"VA", (.mul "G4" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_VM : (explutCircuit S).buffer? "VM" = some ⟨"VM", (.mul "G4" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_VC : (explutCircuit S).buffer? "VC" = some ⟨"VC", (.mul "G4" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_VG : (explutCircuit S).buffer? "VG" = some ⟨"VG", (.mul "G4" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_big : (explutCircuit S).buffer? "big" = some ⟨"big", (.mul "CD" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_big2 : (explutCircuit S).buffer? "big2" = some ⟨"big2", (.mul "CD" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_Ar : (explutCircuit S).buffer? "Ar" = some ⟨"Ar", (.mul (.mul "W" "M4") "N"), "K"⟩ := rfl
@[simp] theorem bufsf_cr : (explutCircuit S).buffer? "cr" = some ⟨"cr", (.mul (.mul "W" "C2") "N"), "K"⟩ := rfl
@[simp] theorem bufsf_coef : (explutCircuit S).buffer? "coef" = some ⟨"coef", (.mul "W" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_yk : (explutCircuit S).buffer? "yk" = some ⟨"yk", (.mul "W" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_gk : (explutCircuit S).buffer? "gk" = some ⟨"gk", (.mul "W" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_tg : (explutCircuit S).buffer? "tg" = some ⟨"tg", (.mul "W" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_zk : (explutCircuit S).buffer? "zk" = some ⟨"zk", (.mul (.mul "W" "K") "N"), "K"⟩ := rfl
@[simp] theorem bufsf_sB : (explutCircuit S).buffer? "sB" = some ⟨"sB", (.mul "BC" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_sT : (explutCircuit S).buffer? "sT" = some ⟨"sT", (.mul "Tn" "N"), "K"⟩ := rfl

end Buffers

theorem buffers_explutCircuit (S : ℕ) : (explutCircuit S).buffers = explutRaw.buffers := rfl

theorem noBufVar_i (S : ℕ) : NoBufVar (explutCircuit S) "i" := by
  unfold NoBufVar; rw [buffers_explutCircuit]; decide
theorem noBufVar_j (S : ℕ) : NoBufVar (explutCircuit S) "j" := by
  unfold NoBufVar; rw [buffers_explutCircuit]; decide
theorem noBufVar_k (S : ℕ) : NoBufVar (explutCircuit S) "k" := by
  unfold NoBufVar; rw [buffers_explutCircuit]; decide
theorem noBufVar_t (S : ℕ) : NoBufVar (explutCircuit S) "t" := by
  unfold NoBufVar; rw [buffers_explutCircuit]; decide

theorem lookup_cons_ite {α : Type} (a k : String) (v : α) (l : List (String × α)) :
    List.lookup a ((k, v) :: l) = if a = k then some v else List.lookup a l := by
  simp [List.lookup]; split <;> simp_all

theorem pow_hint {t B j : ℕ} (ht : t < B) (hj : j < 2 ^ t) : 2 ^ t + j < 2 ^ B := by
  have h1 : 2 ^ (t + 1) ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) ht
  rw [Nat.pow_succ] at h1
  omega

/-- The powers `2 ^ x` in an expression. -/
def powsIn : Lean.Expr → List Lean.Expr
  | e@(.app f a) =>
    if e.isAppOfArity ``HPow.hPow 6 then e :: powsIn a else powsIn f ++ powsIn a
  | .mdata _ b => powsIn b
  | _ => []

open Lean Meta Elab Tactic in
/-- For hypotheses `j < 2 ^ t` and `t < B`, add `2 ^ t + j < 2 ^ B`; for every other power
`2 ^ x` of the goal that bounds no hypothesis, add `0 < 2 ^ x`. -/
elab "sf_pow" : tactic => withMainContext do
  let lctx ← getLCtx
  let hyps := lctx.foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d
  let mut bounds : Array Lean.Expr := #[]
  for hj in hyps do
    let ty ← instantiateMVars hj.type
    let some (_, _, _, p) := ty.app4? ``LT.lt | continue
    bounds := bounds.push p
    unless p.isAppOfArity ``HPow.hPow 6 do continue
    let tExp := p.appArg!
    for ht in hyps do
      let ty2 ← instantiateMVars ht.type
      let some (_, _, t', b') := ty2.app4? ``LT.lt | continue
      if ← isDefEq t' tExp then
        let pf ← mkAppM ``pow_hint #[ht.toExpr, hj.toExpr]
        let pty ← inferType pf
        bounds := bounds.push (← mkAppM ``HPow.hPow #[mkNatLit 2, b'])
        liftMetaTactic fun g => do
          let (_, g') ← (← g.assert `hpow pty pf).intro1
          return [g']
  let goal ← instantiateMVars (← getMainTarget)
  for p in powsIn goal do
    let mut covered := false
    for b in bounds do
      if ← isDefEq b p then covered := true
    unless covered do
      bounds := bounds.push p
      let pf ← mkAppM ``Nat.two_pow_pos #[p.appArg!]
      let pty ← inferType pf
      liftMetaTactic fun g => do
        let (_, g') ← (← g.assert `hpos pty pf).intro1
        return [g']

open Lean Meta Elab Tactic in
/-- Replace the bound `b` of each hypothesis `a < b` by `a + r + 1` everywhere. -/
elab "sf_subst" : tactic => do
  for _ in [0:12] do
    let found ← withMainContext do
      let lctx ← getLCtx
      let mut res : Option LocalDecl := none
      for d in lctx do
        if d.isImplementationDetail then continue
        let ty ← instantiateMVars d.type
        if let some (α, _, _, _) := ty.app4? ``LT.lt then
          if α.isConstOf ``Nat then
            res := some d
            break
      return res
    let some d := found | return
    withMainContext do
      let h ← Term.exprToSyntax d.toExpr
      evalTactic (← `(tactic| obtain ⟨_r, hr⟩ := Nat.exists_eq_add_of_lt $h))
    withMainContext do
      let lctx ← getLCtx
      let some d' := lctx.find? d.fvarId | pure ()
      liftMetaTactic fun g => do return [← g.clear d'.fvarId]
    evalTactic (← `(tactic| try simp only [hr] at *))
    evalTactic (← `(tactic| try clear hr))

/-- The equations of the named sizes, down to `K`, `N`, `b`, `mb`, `κ` and the word lengths. -/
macro "sf_env" : tactic => `(tactic| simp only [env_C2, env_M4, env_G4, env_AD, env_CD, env_BC,
  env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_P, env_ch, env_cca, env_ccb, env_cci,
  env_cc0, env_ccm, env_Cc, env_kE, env_kL, env_KC, env_RB, env_Lmpk, env_LT, env_Lmsk, env_Lct,
  env_Lkey, env_Lsk, env_Tn, env_J2, env_W] at *)

/-- An inequality between sizes, inside loops. -/
macro "sf_arith" : tactic => `(tactic| ((try sf_env) <;> (sf_pow; sf_subst; (try ring_nf at *) <;> omega)))

/-- `Option.getD_some`, not as a definitional lemma: `simp` then rewrites with a proof instead of
a definitional unfolding, which would unfold the sizes `envG S κ x` in the kernel. -/
theorem getD_some_sf {α : Type} (a b : α) : (some a).getD b = a := Option.getD_some.trans (Eq.refl a)

theorem noBufVar_row (S : ℕ) : NoBufVar (explutCircuit S) "row" := by
  unfold NoBufVar; rw [buffers_explutCircuit]; decide
theorem noBufVar_col (S : ℕ) : NoBufVar (explutCircuit S) "col" := by
  unfold NoBufVar; rw [buffers_explutCircuit]; decide

theorem tensor_cell_bound {o cols rows len r c N : ℕ} (hc : c < cols) (hr : r < rows)
    (hb : (o + rows * cols) * N ≤ len * N) :
    o * N + (cols * N * r + N * c) + N ≤ len * N := by
  have h : r * cols + c + 1 ≤ rows * cols := by
    have h' := Nat.mul_le_mul_right cols hr
    rw [Nat.succ_mul] at h'
    omega
  calc
    _ = (o + (r * cols + c + 1)) * N := by ring
    _ ≤ _ := (Nat.mul_le_mul_right N (Nat.add_le_add_left h o)).trans hb

theorem tensor_scratch_bound (S κ : ℕ) :
    envG S κ "N" ≤ envG S κ "M4" * envG S κ "N" := by
  rw [env_M4, envD_K]
  exact Nat.le_mul_of_pos_left _ (by have := (Dim.dims S κ).K_pos; omega)

/-- Row and column have the same bound. Keep the row inequality independent of the
column when checking the accumulator inside the inner loop. -/
theorem ct_row_bound {n r N : ℕ} (hr : r < n) : N * r + N ≤ n * N := by
  rw [Nat.mul_comm N r, ← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hr

theorem ct_cell_bound {n len r c N : ℕ} (hc : c < n) (hr : r < n)
    (hb : n * n * N ≤ len * N) :
    n * N * r + N * c + N ≤ len * N := by
  simpa using tensor_cell_bound (o := 0) hc hr (N := N) (len := len) (by simpa using hb)

theorem pk_plain_bound {cols rows len r c N : ℕ} (hc : c < cols) (hr : r < rows)
    (hb : rows * cols * N ≤ len * N) :
    cols * N * r + N * c + N ≤ len * N := by
  simpa only [Nat.zero_mul, Nat.zero_add] using
    tensor_cell_bound (o := 0) (len := len) (N := N) hc hr (by simpa using hb)

theorem noBufVar_gc (S : ℕ) : NoBufVar (explutCircuit S) "gc" := by
  unfold NoBufVar; rw [buffers_explutCircuit]; decide
theorem noBufVar_gr (S : ℕ) : NoBufVar (explutCircuit S) "gr" := by
  unfold NoBufVar; rw [buffers_explutCircuit]; decide

/-- Read one ring from a two-row matrix. -/
theorem digit_read_bound {S κ c r : ℕ} (hc : c < envG S κ "C2") (hr : r < 2) :
    envG S κ "C2" * envG S κ "N" * r + envG S κ "N" * c + envG S κ "N" ≤
      envG S κ "M4" * envG S κ "N" := by
  refine pk_plain_bound hc hr ?_
  rw [env_C2, env_M4]
  exact le_of_eq (by ring)

/-- Each column has two consecutive blocks of K digit rings. -/
theorem digit_write_bound {S κ c r : ℕ} (hc : c < envG S κ "C2") (hr : r < 2) :
    envG S κ "C2" * envG S κ "N" * c + envG S κ "K" * envG S κ "N" * r +
      envG S κ "K" * envG S κ "N" ≤ envG S κ "G4" * envG S κ "N" := by
  rw [env_C2, Nat.mul_assoc 2]
  refine (pk_plain_bound (len := envG S κ "C2" * 2) hr hc le_rfl).trans ?_
  rw [env_C2, env_G4]
  exact le_of_eq (by ring)

/-- Unfold `Safe` for nodes of `explutCircuit S` and prove the size inequalities. -/
macro "sf_safe" : tactic => `(tactic| (
  simp only [ctRows, dotRow, pkRows, pkCell, tensorRows, tensorRow, SafeAll, Safe, List.map_cons, List.map_nil, Size.eval, outShape_RAdd, outShape_RSub, outShape_MatMulT, outShape_VecMat, outShape_Aut, outShape_GInvT, outShape_GDec, outShape_ScaleG, outShape_MonoMul, outShape_EncBit, outShape_LutCoefs, outShape_Decode, outShape_InBox, outShape_Mask, outShape_SampleBox, outShape_Pack, outShape_Unpack, outShape_Frame, outShape_Const, outShape_RotBlocks, outShape_Field, outShape_TableParse, true_and, and_true,
    digitRows, noBufVar_gc, noBufVar_gr, noBufVar_row, noBufVar_col, noBufVar_i, noBufVar_j, noBufVar_k, noBufVar_t]
  simp (config := {decide := true}) only [RAdd, RSub, MatMulT, VecMat, Aut, GInvT, GDec, ScaleG, MonoMul, EncBit, LutCoefs, Decode, InBox, Mask, SampleBox, Pack, Unpack, Frame, Const, RotBlocks, Field, TableParse,
    List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, InOK, OutOK, MoveOK, OneOK, bufOK_some,
    bufsf_sin, bufsf_sout, bufsf_ein, bufsf_eout, bufsf_kin, bufsf_kout, bufsf_din, bufsf_dout, bufsf_xlen, bufsf_klen, bufsf_dlen, bufsf_klo, bufsf_flen, bufsf_fok, bufsf_tok, bufsf_vok, bufsf_bok, bufsf_zbit, bufsf_mu, bufsf_wM, bufsf_wS, bufsf_wC, bufsf_wT, bufsf_wX, bufsf_wU, bufsf_xb, bufsf_tab, bufsf_mode, bufsf_mpk, bufsf_tr, bufsf_ct, bufsf_key, bufsf_one, bufsf_r1, bufsf_acc, bufsf_e10, bufsf_e01, bufsf_sv, bufsf_sw, bufsf_g0, bufsf_g1, bufsf_x1, bufsf_x2, bufsf_x3, bufsf_g2, bufsf_ck, bufsf_ccur, bufsf_Acur, bufsf_Ak, bufsf_Mid, bufsf_Gc, bufsf_Cm, bufsf_aG, bufsf_tA, bufsf_zero, bufsf_VA, bufsf_VM, bufsf_VC, bufsf_VG, bufsf_big, bufsf_big2, bufsf_Ar, bufsf_cr, bufsf_coef, bufsf_yk, bufsf_gk, bufsf_tg, bufsf_zk, bufsf_sB, bufsf_sT, Component.env, lookup_cons_ite, pt, Index.eval, List.sum_nil, List.sum_cons, Size.eval,
    List.map_nil, List.map_cons, zero_add, add_zero, ite_true, ite_false, getD_some_sf,
    List.lookup_nil, le_refl, true_and, and_true, implies_true, Nat.mul_one, Nat.one_mul, bindVar]
  repeat' (first | apply And.intro | intro _ _)
  all_goals first
    | (with_reducible apply digit_read_bound <;> assumption)
    | (with_reducible apply digit_write_bound <;> assumption)
    | (with_reducible exact tensor_scratch_bound _ _)
    | (rename_i r hr j hj c hc
       first
         | (with_reducible refine tensor_cell_bound hc hr ?_)
         | (with_reducible refine tensor_cell_bound hj hr ?_)
         | (with_reducible refine pk_plain_bound hc hj ?_)
         | (with_reducible refine pk_plain_bound hj hr ?_)
       clear hc hj hr c j r
       sf_arith)
    | (rename_i r hr c hc; (with_reducible refine pk_plain_bound hc hr ?_); clear hc hr c r; sf_arith)
    | (rename_i r hr c hc; (with_reducible refine tensor_cell_bound hc hr ?_); clear hc hr c r; sf_arith)
    | (rename_i r hr c hc; with_reducible exact ct_row_bound hr)
    | (rename_i r hr c hc; (with_reducible refine ct_cell_bound hc hr ?_); clear hc hr c r; sf_arith)
    | sf_arith))

/-- Each digit loop writes only its output buffer. -/
theorem writes_digitRows (x z : String) : writes (digitRows x z) = [z] := rfl

/-! Check each digit loop once in its caller's environment. The full safety
proofs can then simplify these nodes before opening the other loops. -/

theorem safe_digitRows_Acur (S κ i : ℕ) :
    Safe (explutCircuit S) κ (digitRows "Acur" "VA")
      (bindVar (envG S κ) "i" i) := by
  sf_safe

theorem safe_digitRows_Cm (S κ i : ℕ) :
    Safe (explutCircuit S) κ (digitRows "Cm" "VC")
      (bindVar (envG S κ) "i" i) := by
  sf_safe

theorem safe_digitRows_Ak (S κ i t j : ℕ) :
    Safe (explutCircuit S) κ (digitRows "Ak" "VA")
      (bindVar (bindVar (bindVar (envG S κ) "i" i) "t" t) "j" j) := by
  sf_safe

theorem safe_digitRows_Mid (S κ i t j : ℕ) :
    Safe (explutCircuit S) κ (digitRows "Mid" "VM")
      (bindVar (bindVar (bindVar (envG S κ) "i" i) "t" t) "j" j) := by
  sf_safe

theorem safe_digitRows_Gc (S κ i t j : ℕ) :
    Safe (explutCircuit S) κ (digitRows "Gc" "VC")
      (bindVar (bindVar (bindVar (envG S κ) "i" i) "t" t) "j" j) := by
  sf_safe

theorem safe_digitRows_aG (S κ i j : ℕ) :
    Safe (explutCircuit S) κ (digitRows "aG" "VG")
      (bindVar (bindVar (envG S κ) "i" i) "j" j) := by
  sf_safe

end AdvancedCryptography.ExpLUT.Arch
