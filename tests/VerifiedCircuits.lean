import SigabaNeoStd.Lattices.PKE.Regev.DirectKey
import SigabaNeoStd.Lattices.PKE.Regev.Direct
import SigabaNeoStd.Circuit.Direct.Count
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

-- The registered controller itself uses the direct block at every input length.
example (k n : Nat) :
    (Regev.data.controllers k Primitives.PublicKeyEncryption.Alg.Dec).gates n =
      (Circuit.Direct.Block.decrypt (Regev.Math.dim k) (Regev.Math.width k)).work :=
  Regev.decDriver_gates k n

example (k n : Nat) : (Regev.data.controllers k Primitives.PublicKeyEncryption.Alg.KeyGen).gates n =
    ((Regev.keyDriver (Circuit.Direct.coinValue 0) k).logic n).work :=
  Circuit.Direct.Driver.gates _ _
example (k n : Nat) : (Regev.data.controllers k Primitives.PublicKeyEncryption.Alg.Enc).gates n =
    ((Regev.encDriver (Circuit.Direct.coinValue 0) k).logic n).work :=
  Circuit.Direct.Driver.gates _ _

#guard (Regev.decBlock 128).work = 109910478088
#guard ((Circuit.Direct.costs Regev.regev 128).toOption.bind (·.lookup "Dec")) ==
  some (Regev.decBlock 128).work

-- Returning eleven bits requires fourteen code bits, including the tag and delimiter.
#guard (Circuit.eventCode (.inl (List.replicate 11 true) : Circuit.Event 0)).log2 + 1 = 14

-- Overflow of either population count is allowed, including at width one.
example (n w eta : Nat) : Circuit.Direct.Certified Regev.CBD [n,w,eta] :=
  Regev.certified_cbd n w eta

-- The public seed request uses only wires at every input length.
example (k n : Nat) : ((Regev.encRequest k).controller (ops := 2)).gates n = 0 :=
  Circuit.Direct.request_gates _ _ _ _

-- Check the physical output port of both phases.
open Circuit.Direct in
example (n w : Nat) : (replyPrefix n w).work = n/2 * (w*4) := replyPrefix_work n w

open Circuit.Direct in
#guard ((once (request (1 : Fin 2) 2 (fun _ => .wires fun i => .input (2*i+1)))
  (receive 4)).controller (ops := 2)).read [[true,false]] ==
    Circuit.eventCode (.inr (.inr (1,[true,false])) : Circuit.Event 2)

open Circuit.Direct in
#guard ((once (draw 3) (receive 2)).controller (ops := 0)).read [[true,false],[false,true]] ==
  Circuit.eventCode (.inl [false,true] : Circuit.Event 0)

-- A logarithm of a word length must not obscure the leading term of the actual program.
#guard (Regev.regev.report.map fun (n, _, o) => (n, [o.work, o.latency, o.componentSum])) ==
  [("KeyGen", List.replicate 3 (some ⟨12, 4⟩)), ("Enc", List.replicate 3 (some ⟨12, 4⟩)),
   ("Dec", List.replicate 3 (some ⟨6, 2⟩))]

example : SigabaNeo.Submission.Goal GrowingBranchingPE GrowingBranchingPE.assumptions
    AdvancedCryptography.ExpLUT.data := AdvancedCryptography.ExpLUT

example : AdvancedCryptography.ExpLUT.data.circuit = AdvancedCryptography.ExpLUT.Arch.explut :=
  rfl

example : AdvancedCryptography.ExpLUT.data.Realized := AdvancedCryptography.ExpLUT.1.1.2.2

-- The registered controllers charge the actual compiled packet for every history length.
open Circuit.Direct AdvancedCryptography.ExpLUT.Arch in
example (k n : Nat) (a : GrowingBranchingPE.Alg) :
    (AdvancedCryptography.ExpLUT.data.controllers k a).gates n =
      (Compiler.generate (coinValue 0) explut k (GrowingBranchingPE.sig a).name n).render.work :=
  Compiler.driver_gates _ _ _ _ _

-- Check the simulator as well as the algorithms exposed by the problem.
open Circuit.Direct AdvancedCryptography.ExpLUT.Arch in
example (s k : Nat) :
    ((Compiler.driver (coinValue 0) (explutCircuit s) k "Sim").controller (ops := 0)).Implements
      ⟨explutCircuit s,"Sim",k⟩ :=
  Compiler.driver_correct _ (NAND.supported s) _ _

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
