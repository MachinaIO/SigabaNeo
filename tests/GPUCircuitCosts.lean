import SigabaNeo.Trusted.Check
import SigabaNeoStd.Circuit.FixedCount
import SigabaNeoStd.Lattices.GPU.Runtime.Execution
import SigabaNeoStd.Lattices.GPU.Trapdoor

/-! Count the actual connected circuits. The limits expose extra copies of
a stage or a tape scan. The general equations are independent of these sizes. -/

open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned
open SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Lattices.GPU

set_option autoImplicit false

run_cmd do
  for root in [``Circuit.countNands_eq,``Word.addressBits_leaves,``Word.readOrZero_work,
      ``PublicDivision.divide_work,``Word.iterate_work,``Word.fill_work,
      ``GaussianSample.Nand.clock_work,``Trapdoor.Gates.squares_work] do
    for ax in ← Lean.collectAxioms root do
      unless SigabaNeo.Check.standardAxioms.contains ax do
        throwError "{root} depends on {ax}"

private def shape (n : Nat) (q : Nat := 17) : Shape := ⟨1,1,n,1,8,fun _ ↦ q⟩

private def count {Γ Δ : List Ty} (s : Subcircuit Γ Δ) := s.circuit.countNands

private def checkSize (name : String) (sizes : List Nat) (bound build : Nat → Nat) : IO Unit := do
  let mut values := #[]
  for n in sizes do
    let actual := build n
    unless actual ≤ bound n && (actual > 0 || bound n == 0) do
      throw (IO.userError s!"{name} at {n} used {actual} NANDs, budget {bound n}")
    values := values.push actual
  IO.println s!"{name} NANDs at {sizes} = {values}"

private def gaussian (words : Nat) :=
  count (GaussianSample.sampler ⟨shape 1,1,0,4,1,words,1,true,fun _ ↦ 0⟩).circuit

def main : IO Unit := do
  -- Sizes count coefficients or words, never assignments to the pins.
  checkSize "Add mod 17" [1,2,8] (10000 * ·) fun n ↦
    count (Arithmetic.operator (shape n) .add).circuit
  checkSize "Add mod 64-bit prime" [1,8] (4500 * ·) fun n ↦
    count (Arithmetic.operator (shape n 18446744069414584321) .add).circuit
  checkSize "NTT" [2,4,8] (fun n ↦ 120000*n*n.log2) fun n ↦
    count (Ntt.operator ⟨shape n,false,fun _ ↦ 3^(8/n)%17,fun _ ↦ 1,fun _ ↦ 0⟩).circuit
  checkSize "Uniform residue" [1,8,32] (fun n ↦ 7000+1000*n) fun n ↦
    count (UniformResidue.sampler ⟨shape 1,n,fun _ ↦ 0⟩).circuit
  checkSize "Uniform interval" [1,8,32] (fun n ↦ 20000+1000*n) fun n ↦
    count (UniformInterval.sampler ⟨shape 1,n,0,17,false,fun _ ↦ 0⟩).circuit
  checkSize "Centered binomial" [64,128,512] (fun n ↦ 3100+66*n) fun n ↦
    count (Cbd.sampler ⟨shape 1,n,true,fun _ ↦ 0⟩).circuit
  -- MP12 includes very wide registers. Exercise complete arithmetic loops
  -- with the same bit widths and iteration counts used by the sampler.
  checkSize "MP12 key draw" [1,4,64] (fun n ↦ 6000+1000*n) fun n ↦
    (Trapdoor.NAND.Draw.draw (fun i ↦ (coins (64*n)).atWord i) 17 0 n).net.countNands
  checkSize "Rounding mask" [128,512,2304] (3 * ·) fun n ↦
    (coins n).fill.net.countNands
  checkSize "Directed squaring" [1,2,14] (30000000 * ·) fun n ↦
    (Trapdoor.Gates.Binary.power n true (coins 1152)).net.countNands
  checkSize "Cutoff squaring" [1,8,224] (4500000 * ·) fun n ↦
    (Trapdoor.Gates.squares n (coins 448)).net.countNands
  checkSize "Gaussian tick" [1,4,32] (fun n ↦ 90000+600*n) fun n ↦
    (GaussianSample.Nand.clock n 2 .fraction 1 (coins (8*(8*n))) (.constant _ 0)).net.countNands
  checkSize "Gaussian proposal" [0,1,2] (fun n ↦ if n = 0 then 0 else 55000000*(n+1)) gaussian
