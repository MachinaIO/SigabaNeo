import VerifiedGate.Code
import VerifiedGate.Split

/-! From the embedded PTX to the actual front-end declaration and instruction tree. -/
namespace VerifiedGate
open Lachesis Lachesis.Front

set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

/-- Compute only the *statements* of the intermediate equalities.
The kernel checks the source bytes and lexing independently. -/
elab "gateChars%" : term => do
  return Lean.toExpr source.toList

private def chars : List Char := gateChars%

private theorem chars_ok : source.toList = chars := by
  have h : source = String.ofList chars := by rfl
  rw [h,String.toList_ofList]

elab "gateTokens%" : term => do
  let some tokens := lex source | throwError "PTX did not lex"
  let lift : Tok → Lean.Expr
    | .word w => Lean.mkApp (Lean.mkConst ``Tok.word) (Lean.toExpr w)
    | .punct c => Lean.mkApp (Lean.mkConst ``Tok.punct) (Lean.toExpr c)
    | .str s => Lean.mkApp (Lean.mkConst ``Tok.str) (Lean.toExpr s)
  Lean.Meta.mkListLit (Lean.mkConst ``Tok) (tokens.map lift)

def tokens : List Tok := gateTokens%

theorem lex_ok : lex source = some tokens := by
  unfold lex
  rw [chars_ok]
  rfl

#print axioms lex_ok

open Lean Elab Term in
elab "gateDecls%" : term => do
  let .ok tops := topsOf (tokens.drop 4) | throwError "PTX declaration parse"
  let .ok term := Parser.runParserCategory (← getEnv) `term (reprStr tops)
    | throwError "PTX declaration syntax"
  elabTerm term (some (← elabType (← `(List Top))))

def tree : List Top := gateDecls%


run_meta Fast.specialize ``decodeKernelText
#print axioms Fast.Eq.Lachesis.Front.decodeKernelText
theorem tree_ok : Fast.Impl.Lachesis.Front.topsOf (.word ".address_size" :: tokens.drop 5) =
    pure tree := by rfl'

theorem arch_ok : Fast.Impl.Lachesis.Front.targetsOf (.word "sm_89" :: .word ".address_size" :: tokens.drop 5) =
    pure (.word ".address_size" :: tokens.drop 5) := by rfl'
theorem header : tokens = .word ".version" :: .word "8.0" :: .word ".target" ::
    .word "sm_89" :: .word ".address_size" :: tokens.drop 5 := by rfl

theorem parsed : topsOf (tokens.drop 4) = .ok tree := by
  rw [Fast.Eq.Lachesis.Front.topsOf]
  exact tree_ok

theorem targets : targetsOf (tokens.drop 3) = .ok (tokens.drop 4) := by
  rw [Fast.Eq.Lachesis.Front.targetsOf]
  exact arch_ok

#print axioms parsed
#print axioms targets

end VerifiedGate
