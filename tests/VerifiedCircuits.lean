import AdvancedCryptography
import SigabaNeoStd.Lattices.PKE.Regev

/-! Closed circuit submissions at their declared problems, including the initial premise checks. -/

namespace SigabaNeo.Tests.VerifiedCircuits

open SigabaNeo.Lattices.PKE
open SigabaNeo.DSL
open AdvancedCryptography.PE.BranchingProgram.Growing

-- The first element stores the low bits of the length. The remaining elements are zero.
#guard SigabaNeo.Circuit.Ops.LenRegion.meaning [3, 2, 5] [[23]] [] == [[3, 0, 0]]
#guard SigabaNeo.Circuit.Ops.LenRegion.meaning [3, 0, 5] [[23]] [] == [[0, 0, 0]]
#guard SigabaNeo.Circuit.Ops.LenRegion.meaning [0, 2, 5] [[23]] [] == [[]]

example : Submission.Goal (BitPKE (fun _ => Bits) (fun _ => Bits) (fun _ => Bits))
    BitPKE.assumptions Regev.data := Regev
example : Regev.data.circuit = Regev.regev := rfl
example : Regev.data.Realized := Regev.1.1.2.2

-- A logarithm of a word length must not obscure the leading term of the actual program.
#guard (Regev.regev.report.map fun (n, _, o) => (n, [o.work, o.latency, o.componentSum])) ==
  [("KeyGen", List.replicate 3 (some ⟨12, 4⟩)), ("Enc", List.replicate 3 (some ⟨12, 4⟩)),
   ("Dec", List.replicate 3 (some ⟨6, 2⟩))]

example : SigabaNeo.Submission.Goal GrowingBranchingPE GrowingBranchingPE.assumptions
    AdvancedCryptography.ExpLUT.data := AdvancedCryptography.ExpLUT

example : AdvancedCryptography.ExpLUT.data.circuit = AdvancedCryptography.ExpLUT.Arch.explut :=
  rfl

example : AdvancedCryptography.ExpLUT.data.Realized := AdvancedCryptography.ExpLUT.1.1.2.2

example : AdvancedCryptography.ExpLUT.data.paper = AdvancedCryptography.ExpLUT.Arch.Paper.book :=
  rfl

open AdvancedCryptography.ExpLUT.Arch.Paper in
example : parameters.Sound := parameters.certified

open AdvancedCryptography.ExpLUT.Arch.Paper in
example : parameters.formulas.length = 12 := rfl

open AdvancedCryptography.ExpLUT.Arch.Paper in
example : SigabaNeo.Paper.Header.fixedSizes parameters = [("S", .w)] := rfl

open AdvancedCryptography.ExpLUT.Arch.Paper in
example : parameters.formulas.head? = some (.binary .member (.atom .w) (.atom .positiveNat)) := rfl

open AdvancedCryptography.ExpLUT.Arch.Paper in
example (n : ℕ) : keyPage.layout = keyPage.atIndex n ∧ keyPage.law.Sound :=
  keyPage.certified n

open AdvancedCryptography.ExpLUT.Arch.Paper in
example : keyPage.start = .positive ∧ decPage.start = .positive ∧
    encPage.start = .all ∧ simPage.start = .all := by exact ⟨rfl, rfl, rfl, rfl⟩

-- The circuit proof must cover every adversary, including algorithms that reject their input.
example (S : ℕ) : AdvancedCryptography.ExpLUT.Red.CostGoal S :=
  AdvancedCryptography.ExpLUT.Red.costGoal

-- The independent verifier also checks definitions that do not occur in a theorem's proof term.
run_cmd do
  let ci ← Lean.getConstInfo ``AdvancedCryptography.ExpLUT.Arch.powsIn
  if ci.isPartial || ci.isUnsafe then
    throwError "the exponent traversal must be a total definition for kernel replay"

end SigabaNeo.Tests.VerifiedCircuits
