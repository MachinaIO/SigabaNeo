import VerifiedGate.Reader
import Proofs.Kit.Kit

/-! Relate the embedded PTX source to the kernel used for execution. -/
namespace VerifiedGate
open Lachesis Lachesis.Front

set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

set_option maxHeartbeats 4600000
set_option maxRecDepth 48000

open Lean Meta Elab Term in
elab "readerType%" : term => inferType (Lean.mkConst ``Fast.Impl.Lachesis.Front.readBody)

abbrev BodyReader : Type := readerType%

open Lean Meta Elab Term in
/-- Abstract the stateful reader in the source decoder and its call frame.
The two applications in `decoded` check that both abstractions are exact. -/
elab "readerFrame%" n:num : term => do
  let d := if n.getNat == 0 then ``Fast.Impl.Lachesis.Front.decodeKernelText
    else ``Reader.subroutine
  let .defnInfo info ← getConstInfo d | throwError "missing reader definition"
  let f := Lean.mkConst ``Fast.Impl.Lachesis.Front.readBody
  withLocalDeclD `reader (← inferType f) fun x => do
    let a := info.value.replace fun t => if t == f then some x else none
    if n.getNat != 0 then return ← mkLambdaFVars #[x] a
    withLocalDeclD `lexer (← inferType (Lean.mkConst ``lex)) fun y => do
      let b := a.replace fun t => if t.isConstOf ``lex then some y else none
      mkLambdaFVars #[x,y] b

noncomputable def shell : BodyReader → (String → Option (List Tok)) → String → Option String → Except String KDecoded :=
  readerFrame% 0
noncomputable def snippet : BodyReader → DM Reader.Result := readerFrame% 1

open Lean Meta Elab Tactic Conv in
/-- Expose a front-end bind, optionally reducing earlier successful binds.
The resulting expression is used only for definitional equality. -/
elab "exposePhase " phase:num : conv => do
  let mut e ← getLhs
  for _ in [:32] do
    let r ← withTransparency .all <| withCanUnfoldPred
      (fun _ c => pure (c.name != ``Bind.bind)) (whnf e)
    unless r.isAppOf ``Bind.bind do throwError "unexpected decoder control flow"
    let args := r.getAppArgs
    let v := args[args.size-2]!
    if phase.getNat = 0 || v.isAppOf ``StateT.run then
      changeLhs r
      return
    let q ← withTransparency .all (whnf v)
    unless q.isAppOf ``Except.ok do throwError "static declaration check did not reduce"
    e := mkApp args.back! q.getAppArgs.back!
  throwError "failed to find the decoder body"

theorem link : @Fast.Impl.Lachesis.Front.decodeKernelText =
    shell (@Fast.Impl.Lachesis.Front.readBody) lex := by rfl
theorem call : snippet (@Fast.Impl.Lachesis.Front.readBody) = Reader.subroutine := by rfl

open Lean Meta Elab Tactic Conv in
/-- Normalize each input separately. In particular, comparing the two
reader calls never asks the unifier to evaluate a stateful loop. -/
elab "substituteBody " proofTerm:term : conv => do
  let v ← getLhs
  unless v.isAppOf ``StateT.run do throwError "expected a reader run"
  let args := v.getAppArgs
  let raw := args[args.size-2]!
  let .defnInfo info ← getConstInfo ``Reader.subroutine | throwError "missing reader"
  let witness (x y : Expr) : MetaM Expr := do
    unless ← withTransparency .all (isDefEq x y) do
      throwError "a decoder argument differs"
    mkExpectedTypeHint (← mkEqRefl x) (← mkEq x y)
  let mut h ← mkEqRefl raw.getAppFn
  for x in raw.getAppArgs, y in info.value.getAppArgs do
    h ← mkAppM ``_root_.congr #[h,← witness x y]
  let run := mkAppN v.getAppFn (args.extract 0 (args.size-2))
  let sub ← mkCongrArg run h
  let init ← mkAppM ``Reader.decoder #[toExpr 0]
  let proof ← mkAppM ``_root_.congr #[sub,← witness args.back! init]
  let fact ← Lean.Elab.Term.elabTerm proofTerm none
  let joined ← mkEqTrans proof fact
  let some (_,_,rhs) := (← inferType joined).eq? | throwError "internal congruence"
  updateLhs rhs joined

theorem decode_shell (f : BodyReader) (g : String → Option (List Tok)) (hg : g source = some tokens)
    (h : (snippet (@f)).run {} = .ok (Reader.finalValue,Reader.decoder 17)) :
    shell (@f) g source (some "explut_gate") = .ok kernel := by
  conv =>
    lhs
    unfold shell
    rw [hg,header]
    exposePhase 0
    rw [arch_ok,pure_bind,tree_ok,pure_bind]
    exposePhase 1
    arg 1
    substituteBody h
  rfl'

theorem decoded : decodeKernelText source (some "explut_gate") = .ok kernel := by
  rw [Fast.Eq.Lachesis.Front.decodeKernelText,link]
  apply decode_shell _ _ lex_ok
  rw [call,Reader.body]

#print axioms decoded

/-- Executable comparison for the independent, native front-end smoke test. -/
def same (d : KDecoded) : Bool :=
  decide (d.body = code ∧ d.sregs = [] ∧ d.V.vars = params ∧
    d.ext = none ∧ d.dirs = [] ∧ d.peers = false ∧ d.paired = false ∧
    d.warned.unfused = 0 ∧ d.warned.uni = 0 ∧ d.warned.guardedUni = 0)

theorem same_kernel {d : KDecoded} (h : same d) : d = kernel := by
  rcases d with ⟨b,s,⟨vs⟩,e,dirs,peers,paired,⟨u,v,w⟩⟩
  simp only [same,decide_eq_true_eq] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

theorem smoke : (decodeKernelText source (some "explut_gate")).toOption.any same := by
  rw [decoded]
  change same kernel = true
  simp [same,kernel]

#print axioms smoke

end VerifiedGate
