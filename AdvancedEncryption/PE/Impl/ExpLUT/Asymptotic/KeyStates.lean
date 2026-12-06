import PE.Impl.ExpLUT.Asymptotic.FamilyPolynomial
import PE.Impl.ExpLUT.Prog.KeyTimeFront
import PE.Impl.ExpLUT.Prog.KeySizeConf

/-! Parameterized transition-table bounds for the compiled ExpLUT key generator. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic

open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Lattices
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyCore

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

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
  if head == some ``max then
    return ← mkAppM ``PolynomiallyBounded.max #[← prove arg[arg.size-2]!, ← prove arg.back!]
  if head == some ``HPow.hPow && !arg.back!.containsFVar idx.fvarId! then
    return ← mkAppM ``PolynomiallyBounded.pow #[← prove arg[arg.size-2]!, arg.back!]
  if head == some ``HSub.hSub then
    return ← mkAppM ``PolynomiallyBounded.tsub #[← prove arg[arg.size-2]!, ← mkLambdaFVars #[idx] arg.back!]
  if head == some ``HDiv.hDiv then
    return ← mkAppM ``PolynomiallyBounded.div #[← prove arg[arg.size-2]!, ← mkLambdaFVars #[idx] arg.back!]
  let family ← mkLambdaFVars #[idx] body
  let goal ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``PolynomiallyBounded #[family])
  let saved ← getGoals
  setGoals [goal.mvarId!]
  try evalTactic (← `(tactic| with_reducible assumption))
  catch _ => withOptions (fun o => o.setBool `pp.explicit true) do throwError "missing polynomial bound for {family}"
  unless (← getGoals).isEmpty do throwError "missing polynomial bound for {family}"
  setGoals saved
  instantiateMVars goal

open Lean Meta Elab Tactic in
elab "key_poly" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some f := t.getAppArgs.back? | throwError "expected polynomial family, got {t}"
  withLocalDeclD `index (mkConst ``Nat) fun n => do
    g.assign (← costTree n ((mkApp f n).headBeta))
  replaceMainGoal []

private theorem db n : (dims n).b = 22 := rfl
private theorem width n : (setting (dims n)).E.W = 2^22 := rfl

noncomputable def tableBound (D : Dims) :=
  (Enum.list (α := BHSource D)).length + (Enum.list (α := BHRow D)).length +
  (Enum.list (α := PublicPos (Wb D) (Jh D) (setting D).τ)).length +
  (Enum.list (α := Jh D × Col (setting D).τ)).length + nPI D + (Enum.list (α := Jh D)).length +
  (Enum.list (α := Wb D × Fin D.K)).length +
  (Enum.list (α := ZIdx (setting D).τ (setting D).E.W)).length +
  (Enum.list (α := KColt D)).length + (Enum.list (α := AssemblySource D)).length

theorem tableBounds (D : Dims) : TrySizeInputs D (tableBound D) := by
  constructor
  · constructor <;> unfold tableBound nPI <;> omega
  all_goals unfold tableBound nPI; omega

private theorem outputLen (D : Dims) :
    (Enum.list (α := KColt D)).length =
      (Enum.list (α := KCol (Wb D) (Jh D) D.K (2 ^ D.b))).length := rfl

private theorem assemblyLen (D : Dims) :
    (Enum.list (α := AssemblySource D)).length =
    (Enum.list (α := PIdx (Wb D) (Jh D) D.K (2 ^ D.b) ⊕ ZIdx D.K (2 ^ D.b))).length := rfl

@[fun_prop] theorem polynomial_nPI : PolynomiallyBounded (fun n => nPI (dims n)) := by
  simp only [nPI, (correction_source_lengths _).2.2, db]
  fun_prop

@[fun_prop] theorem table_poly : PolynomiallyBounded (fun n => tableBound (dims n)) := by
  unfold tableBound
  simp only [fun D => (public_input_lengths D).1, fun D => (public_input_lengths D).2.1,
    fun D => (public_input_lengths D).2.2.1, fun D => (public_input_lengths D).2.2.2.1,
    fun D => (public_input_lengths D).2.2.2.2, fun D => (correction_source_lengths D).1,
    fun D => (correction_source_lengths D).2.1]
  simp only [outputLen, assemblyLen, KCol, PIdx, ZIdx, Wb, BCol, Jh, Col, len_sum,
    Enum.length_prod, len_fin, width, show ∀ n, (setting (dims n)).τ = (dims n).K from fun _ => rfl, db]
  have hk := polynomial_modulusBits
  have hm := polynomial_columns
  have hi := polynomial_nPI
  key_poly

@[fun_prop] theorem polynomial_keyInput : PolynomiallyBounded (fun n => keyInputBound (dims n) predLen) := by
  unfold keyInputBound
  simp only [codecSize_mskEnc, fun D => (keyCodec_lengths D).1, fun D => (keyCodec_lengths D).2, db]
  have hk := polynomial_modulusBits
  have hm := polynomial_columns
  have hn := polynomial_degree
  key_poly

@[fun_prop] theorem polynomial_boxBits : PolynomiallyBounded boxBits := by
  unfold boxBits; fun_prop

private theorem coinCount_poly : PolynomiallyBounded (fun n => nPI (dims n)*(dims n).N*boxBits n) := by fun_prop

theorem polynomial_key_states : PolynomiallyBounded
    (fun n => (keyMB (dims n) (boxBits n) (acceptRadius n) predLen).states) := by
  have ps : PolynomiallyBounded (fun n => (keyProgram (dims n) (boxBits n) (acceptRadius n)).size) := by
    apply PolynomiallyBounded.mono_of_le _ (fun n => size_keyProgram _ _ _ _ _ (tableBounds _) Nat.lt_two_pow_self)
    simp only [keyProgramBudget, keyPrepareBudget, candidateTryBudget, invalidKeyBudget, tryBudget,
      proposalBudget, keyDigitsBudget, correctionCoordBudget, correctionLoadBudget, publicRowBudget,
      publicPositiveBudget, publicNegativeBudget, publicGatherBudget, mpkDOffset, fun D => (keyCodec_lengths D).1,
      fun D => (keyCodec_lengths D).2, keyCodecSize_eq, outputLen, KCol, PIdx, ZIdx, Wb, BCol, Jh, Col, len_sum,
      Enum.length_prod, len_fin, evalInitWeight_eq, gD, gGen, width, db]
    have ht := table_poly
    have hc := coinCount_poly
    have hb := polynomial_boxBits
    have hn := polynomial_nPI
    have hN := polynomial_degree
    have hK := polynomial_modulusBits
    have hC := polynomial_columns
    key_poly
  have guard : PolynomiallyBounded (fun n => (guardP (keyInputBound (dims n) predLen)).size) :=
    .mono_of_le (by fun_prop) fun _ => size_guardP_le _
  simp only [keyMB, XProg.states_toMachineB, XProg.card_state, size_keyGuardP]
  fun_prop

end AdvancedEncryption.ExpLUT.Asymptotic
