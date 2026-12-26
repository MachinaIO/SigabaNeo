import AdvancedEncryption
import SigabaNeoStd.Examples.Regev.Submission

/-! Closed graph submissions at their declared problems, including the initial premise checks. -/

namespace SigabaNeo.Tests.VerifiedGraphs

open SigabaNeo.Examples
open SigabaNeo.DSL
open AdvancedEncryption.PE.BranchingProgram.Growing

example : Submission.Goal (BitPKE (fun _ => Bits) (fun _ => Bits) (fun _ => Bits))
    BitPKE.assumptions Regev.Submission.data := Regev.Submission
example : Regev.Submission.data.graph = Regev.regev := rfl

-- A logarithm of a word length must not obscure the leading term of the actual program.
#guard (Regev.regev.report.map fun (n, _, o) => (n, [o.work, o.latency, o.irSum])) ==
  [("KeyGen", List.replicate 3 (some ⟨12, 4⟩)), ("Enc", List.replicate 3 (some ⟨12, 4⟩)),
   ("Dec", List.replicate 3 (some ⟨6, 2⟩))]

example : SigabaNeo.Submission.Goal GrowingBranchingPE GrowingBranchingPE.assumptions
    AdvancedEncryption.ExpLUT.Submission.data := AdvancedEncryption.ExpLUT.Submission

example : AdvancedEncryption.ExpLUT.Submission.data.graph = AdvancedEncryption.ExpLUT.Arch.explut :=
  rfl

-- The graph proof must cover every adversary, including algorithms that reject their input.
example (S : ℕ) : AdvancedEncryption.ExpLUT.Red.CostGoal S :=
  AdvancedEncryption.ExpLUT.Red.costGoal

-- The independent verifier also checks definitions that do not occur in a theorem's proof term.
run_cmd do
  let ci ← Lean.getConstInfo ``AdvancedEncryption.ExpLUT.Arch.powsIn
  if ci.isPartial || ci.isUnsafe then
    throwError "the exponent traversal must be a total definition for kernel replay"

end SigabaNeo.Tests.VerifiedGraphs
