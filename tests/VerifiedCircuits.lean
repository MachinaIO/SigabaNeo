import SigabaNeoStd.Circuit.Asymptotic
import SigabaNeoStd.Lattices.PKE.Regev.Direct
import SigabaNeoStd.Circuit.Interaction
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

-- Check the schedule installed in the theorem, including the full gate
-- count of every phase. No input or transcript length is part of this API.
open Circuit.Direct in
example (k : Nat) (name : String) :
    (Regev.data.network k name).work =
      ((Compiler.standard Regev.regev k name).phases.map Phase.work).sum :=
  Plan.work_exact _

open Circuit.Direct in
example (k : Nat) :
    (Regev.data.network k "Enc").Implements (ops := Regev.data.oracle.ops)
      ⟨Regev.regev,"Enc",k⟩ :=
  Regev.1.1.2.2 k "Enc"

-- The result includes the final state of any external oracle.
example {σ : Type} (o : Fin Regev.data.oracle.ops × List Bool → StateT σ PMF (List Bool))
    (k : Nat) (a : Primitives.PublicKeyEncryption.Alg) (x : List Bool) (s : σ) :
    Cslib.ProbOracleComp.runWith o
      ((Regev.data.network k (Regev.data.program k a).alg).interact (Regev.data.program k a) x) s =
        (Regev.data.program k a).runWith o x s :=
  Submission.Realized.runWith Regev.1.1.2.2 k a o x s

set_option maxHeartbeats 2000000 in
example : (Regev.data.network 128 "Dec").work = 109910478088 := by decide +kernel
#guard (Circuit.Direct.Compiler.standard Regev.regev 128 "Enc").work == 233142215565692768
#guard (Circuit.Direct.Compiler.standard Regev.regev 128 "KeyGen").work == 16044211092113757312

-- Overflow of either population count is allowed, including at width one.
example (n w eta : Nat) : Circuit.Direct.Certified Circuit.PowerOfTwo.CBD [n,w,eta] :=
  Circuit.PowerOfTwo.certified_cbd n w eta

-- A logarithm of a word length must not obscure the leading term of the actual program.
#guard (Regev.regev.report.map fun (n, _, o) => (n, [o.work, o.latency, o.componentSum])) ==
  [("KeyGen", List.replicate 3 (some ⟨12, 4⟩)), ("Enc", List.replicate 3 (some ⟨12, 4⟩)),
   ("Dec", List.replicate 3 (some ⟨6, 2⟩))]

example : SigabaNeo.Submission.Goal GrowingBranchingPE GrowingBranchingPE.assumptions
    AdvancedCryptography.ExpLUT.data := AdvancedCryptography.ExpLUT

example : AdvancedCryptography.ExpLUT.data.circuit = AdvancedCryptography.ExpLUT.Arch.explut :=
  rfl

example : AdvancedCryptography.ExpLUT.data.Realized := AdvancedCryptography.ExpLUT.1.1.2.2

open AdvancedCryptography.ExpLUT.Arch.NAND in
private def gateCosts : List (String × Size) :=
  [("setup", setupCost Size.kappa symbolic "Kpred"),
   ("enc", encCost Size.kappa symbolic "Kpred"),
   ("keyGen", keyCost Size.kappa symbolic "Kpred" "layers" "rotations"),
   ("dec", decCost Size.kappa symbolic "Kpred" "layers" "rotations"),
   ("Sim", simCost Size.kappa symbolic)]

-- The cost certificate belongs to the submitted network, including Sim.
open AdvancedCryptography.ExpLUT.Arch.NAND in
example : AdvancedCryptography.ExpLUT.data.HasNandCosts gateCosts parameters :=
  AdvancedCryptography.ExpLUT.costs

open AdvancedCryptography.ExpLUT.Arch.NAND in
example (order : List String) :
    AdvancedCryptography.ExpLUT.data.score ⟨_, AdvancedCryptography.ExpLUT.costs⟩ order =
      (Circuit.asymptoticCosts gateCosts (some order) parameters.rates).map (List.map Prod.snd) :=
  rfl

open AdvancedCryptography.ExpLUT.Arch.NAND in
example {k : ℕ} (hk : 0 < k) {row : String × Size} (hr : row ∈ gateCosts) :
    AdvancedCryptography.ExpLUT.data.nandWork row.1 k = row.2.eval k (parameters.value k) := by
  simp only [gateCosts, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact (gateCosts_for_pos width_pos hk).1
  · exact (gateCosts_for_pos width_pos hk).2.1
  · exact (gateCosts_for_pos width_pos hk).2.2.1
  · exact (gateCosts_for_pos width_pos hk).2.2.2.1
  · exact (gateCosts_for_pos width_pos hk).2.2.2.2

-- Exercise the same normalization and priority order as the ranking command.
open AdvancedCryptography.ExpLUT.Arch.NAND Circuit.Asymptotic in
private def expLUTOrders : Option (List (String × Monomial)) := do
  let rows ← Circuit.asymptoticCosts gateCosts (some ["setup", "enc", "keyGen", "dec", "Sim"])
    parameters.rates
  rows.mapM fun (name, key) => do
    let term ← key.head?
    return (name, Factor.order (ofLex term).1)

#guard expLUTOrders == some
  [("setup", [toLex (.index, 20)]), ("enc", [toLex (.index, 19)]),
   ("keyGen", [toLex (.index, 20)]), ("dec", [toLex (.index, 19)]),
   ("Sim", [toLex (.index, 13)])]

-- Project the exact expression for the strength used in the ExpLUT submission.
example : (Size.pow2 (32 * Size.kappa)).toBound? =
    some (AdvancedCryptography.ExpLUT.powTarget 28) := by decide +kernel

-- The simulator belongs to the same submitted family as the four algorithms.
open Circuit.Direct AdvancedCryptography.ExpLUT.Arch in
example (k : Nat) (name : String) :
    (AdvancedCryptography.ExpLUT.data.network k name).work =
      ((Compiler.standard explut k name).phases.map Phase.work).sum :=
  Plan.work_exact _

open Circuit.Direct AdvancedCryptography.ExpLUT.Arch in
example (k : Nat) :
    (AdvancedCryptography.ExpLUT.data.network k "Sim").Implements
      (ops := AdvancedCryptography.ExpLUT.data.oracle.ops) ⟨explut,"Sim",k⟩ :=
  AdvancedCryptography.ExpLUT.1.1.2.2 k "Sim"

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
  let ci ← Lean.getConstInfo ``SigabaNeo.Circuit.Run.powsIn
  if ci.isPartial || ci.isUnsafe then
    throwError "the exponent traversal must be a total definition for kernel replay"

end SigabaNeo.Tests.VerifiedCircuits
