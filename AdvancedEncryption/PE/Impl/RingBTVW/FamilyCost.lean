import PE.Impl.RingBTVW.Prog.WfB2SSize
import PE.Impl.RingBTVW.FamilySetupCost
import PE.Impl.RingBTVW.FamilyMachines
import PE.Impl.RingBTVW.Params.FamilyPolynomial
import PE.Impl.RingBTVW.Prog.SizeConf
import PE.Impl.RingBTVW.Prog.SetupL
import PE.Impl.RingBTVW.Prog.CostConf
import PE.Impl.RingBTVW.Prog.SetupEncDescA
import SigabaNeoStd.Machines.Prog.FamilyCost

/-! Bounds for the transition tables of the growing Ring-BTVW implementation. -/

namespace AdvancedEncryption.RingBTVW.Family
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg
open AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.RingBTVW.Algo


@[fun_prop] private theorem size_literal {k} (t c : Fin k) {f : ℕ → ℕ}
    (h : PolynomiallyBounded f) :
    PolynomiallyBounded (fun n => (natP t c (f n)).size) :=
  PolynomiallyBounded.mono_of_le (g := fun n => 195 * f n + 36) (by fun_prop)
    (fun n => size_natP_le t c _ _ Nat.lt_two_pow_self)

private theorem size_chain (j m : ℕ) :
    PolynomiallyBounded (fun n => (chainP (modulusBits n) 6 16 m j).size) := by
  have leaf (v : ℤ) : PolynomiallyBounded (fun n => (leafP (modulusBits n) 6 v).size) := by
    simp only [leafP, withCount, size_seq]
    fun_prop
  induction m generalizing j with
  | zero => exact leaf _
  | succ m ih =>
    simp only [chainP, size_ifBlank, size_seq]
    fun_prop

@[fun_prop] theorem polynomial_sampler_states :
    PolynomiallyBounded (fun n => (sampler n).P.size) := by
  change PolynomiallyBounded (fun n => (cbdP 16 6 (modulusBits n)).size)
  simp only [cbdP, size_seq]
  have chain := size_chain 0 32
  fun_prop

private theorem setupDet_states :
    PolynomiallyBounded (fun n => (setupDet (N := degree n) (K := modulusBits n) (k := digits n)).size) := by
  simp only [setupDet, c0P, b1P, size_seq, size_frame]
  fun_prop

-- Assemble the algebra without reducing large, index-independent program constants.
open Lean Meta Elab Tactic in
private partial def costTree (idx body : Expr) : TacticM Expr := do
  let body := body.headBeta
  if !body.containsFVar idx.fvarId! then
    return ← mkAppM ``PolynomiallyBounded.const #[body]
  let head := body.getAppFn.constName?
  let arg := body.getAppArgs
  let prove (t : Expr) := costTree idx t
  if head == some ``HAdd.hAdd || head == some ``HMul.hMul then
    let f ← prove arg[arg.size-2]!
    let g ← prove arg.back!
    return ← mkAppM (if head == some ``HAdd.hAdd then ``PolynomiallyBounded.add else ``PolynomiallyBounded.mul) #[f,g]
  if head == some ``HPow.hPow && !arg.back!.containsFVar idx.fvarId! then
    return ← mkAppM ``PolynomiallyBounded.pow #[← prove arg[arg.size-2]!, arg.back!]
  if head == some ``HSub.hSub then
    return ← mkAppM ``PolynomiallyBounded.tsub #[← prove arg[arg.size-2]!, ← mkLambdaFVars #[idx] arg.back!]
  let family ← mkLambdaFVars #[idx] body
  let goal ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``PolynomiallyBounded #[family])
  let saved ← getGoals
  setGoals [goal.mvarId!]
  if body.isAppOf ``XProg.size && body.getAppArgs.back!.isAppOf ``ChiSampler.P then
    evalTactic (← `(tactic| exact polynomial_sampler_states))
  else if body.isAppOf ``XProg.size && body.getAppArgs.back!.isAppOf ``setupDet then
    evalTactic (← `(tactic| exact setupDet_states))
  else
    evalTactic (← `(tactic| first | with_reducible assumption | fun_prop))
  unless (← getGoals).isEmpty do throwError "missing polynomial bound for {family}"
  setGoals saved
  instantiateMVars goal

open Lean Meta Elab Tactic in
elab "cost_tree" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some f := t.getAppArgs.back? | throwError "expected polynomial family, got {t}"
  withLocalDeclD `index (mkConst ``Nat) fun n => do
    g.assign (← costTree n ((mkApp f n).headBeta))
  replaceMainGoal []

private theorem column_count (n : ℕ) :
    (Encode.Enum.list (α := Fin (config n).d)).length = columns n :=
  Algo.len_fin _

theorem polynomial_setup_states :
    PolynomiallyBounded (fun n => ((machines n).setup).states) := by
  change PolynomiallyBounded (fun n => ((setupP (digit_capacity n) (config n) (sampler n)).toMachineT 94 91 nInS).states)
  simp only [states_toMachineT, card_state, setupP, coinsF, repF, withCount, forN, size_seq,
    size_frame, size_loop, nBj, nRowC, nRowD, Encode.Enum.length_prod, column_count, Algo.len_fin, Algo.len_col,
    Prog.len_Index]
  have hA (n : ℕ) : (Encode.Enum.list (α := (Sdw (N := degree n) (digit_capacity n)).Attr)).length = nA := Algo.len_fin _
  simp only [hA, show ∀ n, (config n).d = columns n from fun _ => rfl]
  have hd := setupDet_states
  cost_tree

private theorem config_d (n : ℕ) : (config n).d = columns n := rfl
private theorem config_w (n : ℕ) : (config n).w = floodBits n := rfl

private theorem attr_len (n : ℕ) :
    (Encode.Enum.list (α := (Sdw (N := degree n) (digit_capacity n)).Attr)).length = nA :=
  Algo.len_fin _

private theorem index_len (n : ℕ) :
    (Encode.Enum.list (α := (Sdw (N := degree n) (digit_capacity n)).ctBits.Index)).length =
      2*(2*digits n*(digits n*degree n)) := Prog.len_Index _

theorem polynomial_enc_states :
    PolynomiallyBounded (fun n => ((machines n).enc).states) := by
  change PolynomiallyBounded (fun n => ((encP (digit_capacity n) (config n) (sampler n)).toMachineT 120 122 _).states)
  simp only [states_toMachineT, card_state, encP, encParseP, ufChunk, dropChunk, encTail, tmplList,
    natL, entB, entF, coinsF, zerosF, repF, withCount, forN, size_seq, size_frame, size_loop,
    nR_eq, nE_eq, ctLen, nJenc, nTrap, Encode.Enum.length_prod, column_count, Algo.len_fin,
    Prog.len_col, Prog.len_trap, attr_len, index_len, Prod.fst, Prod.snd]
  simp only [config_d, config_w]
  cost_tree

private abbrev hk (n : ℕ) := digit_capacity n
private noncomputable abbrev cfg (n : ℕ) := config n

private noncomputable def literalSum (n : ℕ) := ((tmplList (hk n) (cfg n)).map Prod.snd).sum

private noncomputable def workspace (n : ℕ) :=
  nInE (hk n) (cfg n) + literalSum n + modulusBits n + floodBits n +
    nE (N := degree n) (hk n) + nR (hk n) (cfg n) + columns n * degree n +
    2 * digits n * degree n + degree n * modulusBits n + degree n + 1

private theorem input_poly : PolynomiallyBounded (fun n => nInE (hk n) (cfg n)) := by
  simp only [nInE, Encode.Enum.length_prod, column_count, Algo.len_fin, Prog.len_trap, Prog.len_col,
    attr_len, index_len]
  simp only [config_d]
  fun_prop

private theorem literals_poly : PolynomiallyBounded literalSum := by
  unfold literalSum
  simp only [tmplList, ctLen, nJenc_eqA, nTrap_eqA, config_d, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Prod.snd]
  fun_prop

private theorem workspace_poly : PolynomiallyBounded workspace := by
  unfold workspace
  simp only [nR_eq, nE_eq, config_d]
  have h := input_poly
  have h' := literals_poly
  fun_prop

private theorem workspace_ok (n : ℕ) :
    UB (encP (hk n) (cfg n) (sampler n)) (workspace n)
      (parseET (hk n) (cfg n) (workspace n) + (encST (hk n) (cfg n) (sampler n).B (parseEG (workspace n)) +
        encTT (hk n) (cfg n) (encS (hk n) (cfg n) (sampler n).B (parseEG (workspace n)))))
      (4 * encS (hk n) (cfg n) (sampler n).B (parseEG (workspace n)) + 1) := by
  have hi : nInE (hk n) (cfg n) ≤ workspace n := by unfold workspace; omega
  have hp : workspace n ≤ parseEG (workspace n) := by simp only [parseEG]; omega
  have hp' : parseEG (workspace n) ≤ encS (hk n) (cfg n) (sampler n).B (parseEG (workspace n)) := by
    simp only [encS]; omega
  have ht := sampler_threshold n
  have hn (p) (h : p ∈ tmplList (hk n) (cfg n)) : p.2 ≤ literalSum n :=
    List.le_sum_of_mem (List.mem_map_of_mem h)
  apply ub_encP _ _ _ (sampler n).pres6
  all_goals first
    | intro p h; exact (hn p h).trans (le_trans (by unfold workspace; omega) (hp.trans hp'))
    | unfold nInE at hi; omega
    | simp only [bCoins, Bnd.count, bCoin, bEntB, bEntF, bZeros, Bnd.prim, Bnd.seq,
        Algo.len_fin, Algo.len_col, nR_eq, nE_eq] at *
      try simp only [config_d, config_w] at *
      change _ ≤ parseEG (workspace n)
      apply le_trans _ hp
      unfold workspace
      simp only [column_count, Algo.len_fin, Prog.len_col, nE_eq, nR_eq]
      try simp only [config_d, config_w]
      omega

private theorem parse_time_poly : PolynomiallyBounded (fun n => parseET (hk n) (cfg n) (workspace n)) := by
  have hw := workspace_poly
  unfold parseET dropCT ufCT forT loopT
  simp only [Encode.Enum.length_prod, column_count, Algo.len_fin, Prog.len_trap, Prog.len_col, attr_len, index_len]
  simp only [config_d]
  fun_prop

private theorem parse_space_poly : PolynomiallyBounded (fun n => parseEG (workspace n)) := by
  have h := workspace_poly
  simp only [parseEG]
  cost_tree

private theorem sampler_space_poly {M : ℕ → ℕ} (h : PolynomiallyBounded M) :
    PolynomiallyBounded (fun n => encS (hk n) (cfg n) (sampler n).B (M n)) := by
  simp only [encS_eq, encSN, sampler_width, sampler_scratch, (bEntB_as ..).1, (bEntB_as ..).2,
    (bEntF_as ..).1, (bEntF_as ..).2, nR_eq, nE_eq, column_count,
    Algo.len_fin, Algo.len_col]
  simp only [config_d, config_w]
  cost_tree

private theorem sampler_time_poly {M : ℕ → ℕ} (h : PolynomiallyBounded M) :
    PolynomiallyBounded (fun n => encST (hk n) (cfg n) (sampler n).B (M n)) := by
  apply PolynomiallyBounded.mono_of_le _ (fun n => encST_le _ _ (sampler_linear n)
    (lin_bEntB _ _) (lin_bEntF _ _) (M n))
  simp only [encSTL, linX, linC, samplerFactor, sampler_width, sampler_scratch,
    (bEntB_as ..).1, (bEntB_as ..).2, (bEntF_as ..).1, (bEntF_as ..).2,
    nR_eq, nE_eq, column_count, Algo.len_fin, Algo.len_col]
  simp only [config_d, config_w]
  cost_tree

private theorem tail_time_poly {M : ℕ → ℕ} (h : PolynomiallyBounded M) :
    PolynomiallyBounded (fun n => encTT (hk n) (cfg n) (M n)) := by
  have ht : PolynomiallyBounded (fun n => natLT (tmplList (hk n) (cfg n)) (M n)) := by
    apply PolynomiallyBounded.mono_of_le _ (fun n => natLT_le _ (M n) (literalSum n)
      (fun p hp => List.le_sum_of_mem (List.mem_map_of_mem hp)))
    have hlen n : (tmplList (hk n) (cfg n)).length = 27 := rfl
    simp only [hlen]
    have hl := literals_poly
    cost_tree
  have hc : PolynomiallyBounded (fun n => SigabaNeo.Tape.Prog.timeBound encCoreP (M n)) :=
    PolynomiallyBounded.mono_of_le (by fun_prop) fun n => tb_encCoreP (M n)
  unfold encTT Prog.appT forT loopT stepT
  cost_tree

theorem polynomial_enc_clock : PolynomiallyBounded (fun n => ((machines n).enc).time) := by
  have hh (n : ℕ) := workspace_ok n (SigabaNeo.Tape.Prog.inputBound 120 (nInE (hk n) (cfg n))) (by
    intro i
    simp only [SigabaNeo.Tape.Prog.inputBound, Function.update_apply]
    split_ifs
    · unfold workspace; omega
    · exact Nat.zero_le _)
  apply PolynomiallyBounded.mono_of_le (g := fun n => 2*nInE (hk n) (cfg n)+2 +
    (parseET (hk n) (cfg n) (workspace n) + (encST (hk n) (cfg n) (sampler n).B (parseEG (workspace n)) +
      encTT (hk n) (cfg n) (encS (hk n) (cfg n) (sampler n).B (parseEG (workspace n))))) +
      (2*(4*encS (hk n) (cfg n) (sampler n).B (parseEG (workspace n))+1)+2))
  · have hi := input_poly
    have hpt := parse_time_poly
    have hst := sampler_time_poly parse_space_poly
    have hs := sampler_space_poly parse_space_poly
    have htt := tail_time_poly hs
    cost_tree
  · intro n
    change (encMP _ _ _).time ≤ _
    rw [time_encMP]
    exact Nat.add_le_add (Nat.add_le_add_left (hh n).1 _)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ ((hh n).2 122)) _)

open WB2 SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Encode
open SigabaNeo.Tape.Prog

@[fun_prop] private theorem poly_tree_height {f g : ℕ → ℕ} (hf : PolynomiallyBounded f)
    (hg : PolynomiallyBounded g) : PolynomiallyBounded (fun n => treeHeight (f n) (g n)) := by
  unfold treeHeight
  simp only [Fintype.card_prod, Fintype.card_fin]
  apply PolynomiallyBounded.mono_of_le (g := fun n => 2*g n*f n+1) (by fun_prop)
  exact fun _ => Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)

local macro "layout_poly" : tactic => `(tactic| (
  simp only [offB, offW, offPsi, offR, lenPsi, lenPK, lenKA, lenZ, lenT, lenCj,
    lPsi, fixLen, fencLen, wEnc, rmTEnc, rmEnc, matTEnc, eEnc, pkEnc, ctEnc,
    rowL, matEnc, Encode.Enum.length_prod, Algo.len_fin, Prog.len_col, Prog.len_trap,
    attr_len, index_len, Prog.len_AI]
  try simp only [config_d, config_w]
  fun_prop))

@[fun_prop] private theorem poly_offB : PolynomiallyBounded (fun n => offB (cfg n)) := by layout_poly
@[fun_prop] private theorem poly_offW : PolynomiallyBounded (fun n => offW (hk n) (cfg n)) := by layout_poly
@[fun_prop] private theorem poly_offR : PolynomiallyBounded (fun n => offR (hk n) (cfg n)) := by layout_poly
@[fun_prop] private theorem poly_offPsi : PolynomiallyBounded (fun n => offPsi (hk n) (cfg n)) := by layout_poly
@[fun_prop] private theorem poly_lenPsi : PolynomiallyBounded (fun n => lenPsi (degree n) (modulusBits n) (digits n)) := by layout_poly

/-- The register code for the branching program is shared. Only the serialized numeric
templates contribute size-dependent states to the compiled stream interpreter. -/
theorem polynomial_stream_states : PolynomiallyBounded (fun n => (stream n).size) := by
  simp only [stream, size_wfB2S, tmpl31, WB2.stepT, WB2.stepG, wordsT, wordsG, keyT,
    List.cons_append, List.nil_append, tmplP, size_seq, Prod.fst, Prod.snd,
    VT, VG, nPos, lenA]
  simp only [config_d]
  cost_tree

end AdvancedEncryption.RingBTVW.Family
