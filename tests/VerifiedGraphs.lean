import AdvancedEncryption
import SigabaNeoStd.Lattices.PKE.Regev

/-! Closed graph submissions at their declared problems, including the initial premise checks. -/

namespace SigabaNeo.Tests.VerifiedGraphs

open SigabaNeo.Lattices.PKE
open SigabaNeo.DSL
open AdvancedEncryption.PE.BranchingProgram.Growing

-- The first element stores the low bits of the length. The remaining elements are zero.
#guard SigabaNeo.Graph.Ops.LenRegion.meaning [3, 2, 5] [[23]] [] == [[3, 0, 0]]
#guard SigabaNeo.Graph.Ops.LenRegion.meaning [3, 0, 5] [[23]] [] == [[0, 0, 0]]
#guard SigabaNeo.Graph.Ops.LenRegion.meaning [0, 2, 5] [[23]] [] == [[]]

example : Submission.Goal (BitPKE (fun _ => Bits) (fun _ => Bits) (fun _ => Bits))
    BitPKE.assumptions Regev.data := Regev
example : Regev.data.graph = Regev.regev := rfl

-- A logarithm of a word length must not obscure the leading term of the actual program.
#guard (Regev.regev.report.map fun (n, _, o) => (n, [o.work, o.latency, o.irSum])) ==
  [("KeyGen", List.replicate 3 (some ⟨12, 4⟩)), ("Enc", List.replicate 3 (some ⟨12, 4⟩)),
   ("Dec", List.replicate 3 (some ⟨6, 2⟩))]

example : SigabaNeo.Submission.Goal GrowingBranchingPE GrowingBranchingPE.assumptions
    AdvancedEncryption.ExpLUT.data := AdvancedEncryption.ExpLUT

example : AdvancedEncryption.ExpLUT.data.graph = AdvancedEncryption.ExpLUT.Arch.explut :=
  rfl

example : AdvancedEncryption.ExpLUT.data.paper = AdvancedEncryption.ExpLUT.Arch.Paper.book := rfl

open AdvancedEncryption.ExpLUT.Arch.Paper in
example : (parameters.formulas.map SigabaNeo.Paper.Formula.latex).mapM SigabaNeo.Paper.Formula.parse =
    some parameters.formulas ∧ parameters.Sound := parameters.certified

open AdvancedEncryption.ExpLUT.Arch.Paper in
example : parameters.formulas.length = 12 := rfl

open AdvancedEncryption.ExpLUT.Arch.Paper in
example : SigabaNeo.Paper.Header.fixedSizes parameters = [("S", .w)] := rfl

open AdvancedEncryption.ExpLUT.Arch.Paper in
example : parameters.formulas.head? = some (.binary .member (.atom .w) (.atom .positiveNat)) := rfl

open AdvancedEncryption.ExpLUT.Arch.Paper in
example (n : ℕ) : (keyPage.layout.formulas.map SigabaNeo.Paper.Formula.latex).mapM SigabaNeo.Paper.Formula.parse =
    some (keyPage.atIndex n).formulas ∧ keyPage.law.Sound := keyPage.certified n

open AdvancedEncryption.ExpLUT.Arch.Paper in
example : keyPage.start = .positive ∧ decPage.start = .positive ∧
    encPage.start = .all ∧ simPage.start = .all := by exact ⟨rfl, rfl, rfl, rfl⟩

-- The graph proof must cover every adversary, including algorithms that reject their input.
example (S : ℕ) : AdvancedEncryption.ExpLUT.Red.CostGoal S :=
  AdvancedEncryption.ExpLUT.Red.costGoal

-- The independent verifier also checks definitions that do not occur in a theorem's proof term.
run_cmd do
  let ci ← Lean.getConstInfo ``AdvancedEncryption.ExpLUT.Arch.powsIn
  if ci.isPartial || ci.isUnsafe then
    throwError "the exponent traversal must be a total definition for kernel replay"

end SigabaNeo.Tests.VerifiedGraphs
