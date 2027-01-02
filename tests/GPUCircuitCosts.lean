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
      ``Lift.gates_work,``Decompose.rounds_work,``NatWire.divRem_eq,``NatWire.read_mulConst,
      ``MatrixMul.rhsBank_work,``NatWire.window_work,``Trapdoor.NAND.Ram.slots_work,
      ``Trapdoor.NAND.RowSpec.spread_work,``Trapdoor.NAND.Totals.components_work,
      ``Trapdoor.NAND.RawDot.flush_zero_work,
      ``PublicDivision.divide_work,``Word.iterate_work,``Word.fill_work,
      ``Formula.eval_slice,``Trapdoor.NAND.KeyDraw.prepared_work,``Trapdoor.NAND.KeyDraw.pair_work,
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

private def mono (degree rows : Nat) (evalForm : Bool) :=
  let v : Monomial.Input :=
    ⟨{ shape degree with rows },evalForm,0,fun _ ↦ 0,fun _ ↦ 3^(8/degree)%17,fun _ ↦ 0⟩
  count (Monomial.operator v).circuit

private def rotation (degree rows : Nat) (evalForm : Bool) :=
  let v : Automorphism.Input := ⟨{ shape degree with rows },evalForm,0,fun _ ↦ 0⟩
  count (Automorphism.operator v).circuit

private def product (r n q : Nat) (convolution : Bool) :=
  let v : MatrixMul.Input := ⟨{ shape n q with rows := r },1,fun _ ↦ 0,fun _ ↦ 0⟩
  count (MatrixMul.operator v (.dense ⟨convolution,true,convolution⟩)).circuit

private def decompose (digits limbs : Nat) : Decompose.Input :=
  ⟨shape 1 18446744069414584321,65537,digits,true,1,1,fun _ ↦ 0,limbs,8,
    fun _ ↦ 18446744069414584321,false,false,fun _ ↦ 0⟩

private def gadget (digits limbs : Nat) :=
  count (Decompose.operator (decompose digits limbs)).circuit

private def basis (weighted : Bool) (limbs : Nat) :=
  let s : Shape := ⟨1,1,1,2,8,fun k ↦ if k = 0 then 17 else 97⟩
  let v : Basis.Input := ⟨s,fun _ ↦ 0,1,weighted,false,2,2,0,1,limbs,8,
    fun k ↦ ⟨k,1,if k = 0 then 1 else 40⟩,fun _ ↦ ⟨257,1,0,1⟩,fun _ ↦ 1⟩
  count (Basis.operator v).circuit

private def scale (degree words : Nat) :=
  count (Scale.operator ⟨shape degree,words,fun _ ↦ 0,fun _ ↦ 0⟩).circuit

private def lift (degree rows words : Nat) (perPoly : Bool) :=
  count (Lift.operator ⟨{ shape degree with rows },perPoly,true,true,words,fun _ ↦ 0⟩).circuit

-- Keep four secret coefficients as the tower count changes. Run the
-- actual uniform passes, including status, scratch residues and writes.
open Trapdoor Trapdoor.NAND in
private def keyUniform (towers trials : Nat) :=
  let s : Trapdoor.Shape :=
    ⟨512,1,4/towers,[⟨17,16⟩,⟨41,40⟩,⟨97,96⟩,⟨113,112⟩].take towers,
      Trapdoor.Shape.main-1,Trapdoor.Shape.aux-1,
      {columns := 1, publicTrials := 1, secretTrials := trials}⟩
  let u := Driver.pool s .key
  let tape := coins (64*s.keyWords)
  let net := (KeyDraw.prepared s blank tape).share (.constant (Store.offset u 9) 0) fun z x ↦
    Word.collectBlocks (fun i ↦ KeyDraw.uniform s u blank s.basis[i]! i z x) towers
  net.net.countNands

private def sampleShape (columns : Nat) : Trapdoor.Shape :=
  ⟨512,1,1,[⟨17,16⟩],Trapdoor.Shape.main-1,Trapdoor.Shape.aux-1,
    {columns, whiteRounds := 1, whiteTies := 1, proposals := 1, gadgetTrials := 1,
      gadgetTies := 1}⟩

open Trapdoor Trapdoor.NAND in
private def projection (m : Nat) (finish : Bool) :=
  let s := sampleShape m
  let u := Driver.pool s .sample
  let x := coins (Store.offset u 9)
  if finish then ((SamplePlan.finish s u).run x).net.countNands
  else ((SamplePlan.project s u ⟨17,16⟩).run x).net.countNands

-- Start with the row outputs already on pins. This isolates the cost
-- of reducing the warp flags and routing all writes, including status.
open Trapdoor Trapdoor.NAND in
private def whiteStatus (m : Nat) :=
  let s := sampleShape m
  let u := Driver.pool s .sample
  let t := coins (32+(1+64*128)*s.warps)
  (WhiteNoise.write (Driver.Sample.whitePlan s u) u (Ram.initial blank)
    (fun i ↦ t.slice (32+(1+64*128)*i) (1+64*128)) (.ofWord (t.slice 0 32))).net.countNands

open Trapdoor Trapdoor.NAND in
private def gramWrite (digits : Nat) (norm : Bool) :=
  let s : Trapdoor.Shape := ⟨512,1,digits,[⟨17,16⟩],Trapdoor.Shape.main-1,Trapdoor.Shape.aux-1,
    {columns := 1}⟩
  let u := Driver.pool s .key
  let x := coins (Store.offset u 9)
  if norm then
    (Gram.record s u (Store.wires u x) (NatWire.ofWord (x.slice 0 64))).net.countNands
  else ((Gram.identity s u).run x).net.countNands

open Trapdoor Trapdoor.NAND in
private def transformRow (n w p : Nat) (inv : Bool) :=
  let s := { sampleShape 1 with n }
  let u := Driver.pool s .sample
  let x := coins (Store.offset u 9)
  let q : Driver.Fourier :=
    ⟨s,.sample,!inv,w,1,1,1,fun _ ↦ 0,fun _ ↦ p,fun _ ↦ ⟨3,0⟩,fun _ ↦ ⟨3,0⟩⟩
  (Ntt.row q u x 0 1 0).net.countNands

open Trapdoor Trapdoor.NAND in
private def proposalNorm (n : Nat) (dual : Bool) :=
  let s := { sampleShape 1 with n, basis := [if dual then ⟨65537,3⟩ else ⟨17,16⟩] }
  let u := Driver.pool s .sample
  ((Totals.norm s u).run (coins (Store.offset u 9))).net.countNands

open Trapdoor.NAND in
private def ticket (half : Nat) :=
  let x := coins 192
  (Offers.issue (.ofWord (x.slice 128 64)) half (x.slice 0 64) (x.slice 64 64)).net.countNands

open Trapdoor Trapdoor.NAND in
private def matrixDot (inner : Nat) (p : Nat) (scratch : Bool) :=
  let s := { sampleShape inner with basis := [⟨p,p-1⟩] }
  let u := Driver.pool s (if scratch then .sample else .key)
  let q := if scratch then Driver.Sample.adjoint s else Driver.Key.product s ⟨p,p-1⟩ 0
  let x := Store.wires u (coins (Store.offset u 9))
  (Trapdoor.NAND.Matrix.coefficient q u 0 1 0 x 0).wire.net.countNands

private def formulaNodes : SigabaNeo.Paper.Formula → Nat
  | .atom _ => 1
  | .unary _ x => 1 + formulaNodes x
  | .binary _ x y => 1 + formulaNodes x + formulaNodes y

private def gaussian (words : Nat) :=
  count (GaussianSample.sampler ⟨shape 1,1,0,4,1,words,1,true,fun _ ↦ 0⟩).circuit

def main : IO Unit := do
  -- Equation size is separate from the NAND charge. A fixed slice must
  -- not expand every digit of a long random tape into the displayed term.
  let nodes := formulaNodes (Formula.slice 1024 32 8 (.nat (Γ := []) 0)).formula
  unless nodes ≤ 1000 do throw (IO.userError s!"Slice equation used {nodes} nodes")
  -- Sizes count coefficients or words, never assignments to the pins.
  checkSize "Add mod 17" [1,2,8] (10000 * ·) fun n ↦
    count (Arithmetic.operator (shape n) .add).circuit
  checkSize "Add mod 64-bit prime" [1,8] (4500 * ·) fun n ↦
    count (Arithmetic.operator (shape n 18446744069414584321) .add).circuit
  let transformBudget := fun n ↦ 5500*n+650*n*n.log2
  checkSize "NTT" [2,4,8] transformBudget fun n ↦
    count (Ntt.operator ⟨shape n,false,fun _ ↦ 3^(8/n)%17,fun _ ↦ 1,fun _ ↦ 0⟩).circuit
  checkSize "Inverse NTT" [2,4,8] transformBudget fun n ↦
    count (Ntt.operator ⟨shape n,true,fun _ ↦ 3^(16-8/n)%17,fun _ ↦ 17-16/n,fun _ ↦ 0⟩).circuit
  -- Degree three also pays for reduction by a non-power-of-two period.
  checkSize "Monomial shifts" [3,8,32,128] (fun n ↦ 5000+6100*n+300*n*n.log2) fun n ↦
    mono n 1 false
  checkSize "Monomial products" [1,2,4] (fun r ↦ 14000+23000*r) fun r ↦ mono 4 r true
  checkSize "Automorphism slots" [1,2,4] (fun r ↦ 1500+8000*r) fun r ↦ rotation 4 r true
  checkSize "Automorphism coefficients" [1,2,4] (fun r ↦ 2000+28000*r) fun r ↦ rotation 4 r false
  -- Vary output rows without increasing the right operand. In convolution
  -- the product count is quadratic, but input reductions are linear.
  checkSize "Compact matrix rows" [1,4,8] (fun r ↦ 7200+6000*r) fun r ↦ product r 1 17 false
  checkSize "Compact matrix 64-bit" [1,2,4] (fun r ↦ 6400+146300*r) fun r ↦
    product r 1 18446744069414584321 false
  checkSize "Compact convolution" [1,2,4,8] (fun n ↦ n*(11800+1500*n)) fun n ↦
    product 1 n 17 true
  -- Separate source work from the cost of broadcasting to more destinations.
  let digitBudget := fun d l ↦ 12000 + d * (15000 + 3200*l)
  checkSize "Gadget digits" [1,4,8,16,32] (fun d ↦ digitBudget d 4) fun d ↦ gadget d 4
  checkSize "Gadget destinations" [1,4,16] (digitBudget 8) (gadget 8)
  checkSize "Unsigned byte split" [1,8] (fun _ ↦ 0) fun d ↦
    let v := { decompose d 1 with
      s := shape 1 (2^64), compact := true, balanced := false, radix := 256, shift := 0 }
    count (Decompose.operator v).circuit
  checkSize "CRT destinations" [1,4,8] (fun l ↦ 15000+2200*l) (basis false)
  checkSize "Weighted CRT destinations" [1,4,8] (fun l ↦ 11000+2200*l) (basis true)
  -- Only distinct (scalar, limb) pairs pay for a reduction. Lift in
  -- evaluation form broadcasts a residue through pins. Scale still multiplies.
  let scalarBudget := fun words ↦ 500 + 5200*words
  checkSize "Scale coefficients" [1,4,8] (fun n ↦ scalarBudget 4 + 5700*n) fun n ↦ scale n 4
  checkSize "Scale words" [0,1,4,16] (fun w ↦ 5700*4 + if w = 0 then 5000 else scalarBudget w)
    (scale 4)
  checkSize "Lift coefficients" [1,4,8] (fun _ ↦ scalarBudget 4) fun n ↦ lift n 2 4 false
  checkSize "Lift words" [0,1,4,16] (fun w ↦ if w = 0 then 7000 else scalarBudget w) fun w ↦
    lift 4 1 w false
  checkSize "Lift per polynomial" [1,2,4] (fun n ↦ scalarBudget 4 * n) fun n ↦ lift 4 n 4 true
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
  let keyBudget := fun towers trials ↦ 150000 + 42500*towers + 3700*trials
  checkSize "MP12 uniform towers" [1,2,4] (fun n ↦ keyBudget n 32) fun n ↦ keyUniform n 32
  checkSize "MP12 secret trials" [1,8,64] (keyBudget 4) (keyUniform 4)
  checkSize "MP12 projection" [1,2,4] (fun m ↦ 8300*(m+1)) fun m ↦ projection m false
  checkSize "MP12 correction" [1,2,4] (fun m ↦ 43000+7600*m) fun m ↦ projection m true
  checkSize "Gram diagonal" [1,2,4] (650 * ·) fun n ↦ gramWrite n false
  checkSize "Gram records" [1,2,4] (fun n ↦ 3000+6700*n*n) fun n ↦ gramWrite n true
  checkSize "White status" [1,128] (fun m ↦ 470*((m+128)/128)) whiteStatus
  -- Ntt.row dispatches on storage width and degree. Vary the prime
  -- independently. A small prime can still receive a wide operand.
  let nttBudget := fun init step n : Nat ↦ n * (init + step*n.log2)
  let p := Trapdoor.Shape.main
  checkSize "MP12 wide forward" [1,2,4,8] (nttBudget 276000 142000) fun n ↦
    transformRow n 8 18446744069414584321 false
  checkSize "MP12 wide inverse" [1,2,4,8] (nttBudget 551000 142000) fun n ↦
    transformRow n 8 18446744069414584321 true
  checkSize "MP12 small prime forward" [1,2,4,8] (nttBudget 318000 163000) fun n ↦
    transformRow n 8 p false
  checkSize "MP12 small prime inverse" [1,2,4,8] (nttBudget 636000 163000) fun n ↦
    transformRow n 8 p true
  checkSize "MP12 scratch forward" [1,2,4,8] (nttBudget 68000 163000) fun n ↦
    transformRow n 4 p false
  checkSize "MP12 scratch inverse" [1,2,4,8] (nttBudget 136000 38000) fun n ↦
    transformRow n 4 p true
  -- Exercise both a radix-two tail and an all-radix-four transform.
  checkSize "MP12 compact forward" [128,256] (nttBudget 68000 36000) fun n ↦
    transformRow n 4 p false
  checkSize "MP12 compact inverse" [128,256] (nttBudget 136000 36000) fun n ↦
    transformRow n 4 p true
  -- Four interleaved rows, each reducing once per nonempty batch.
  -- Count the last partial batch only in the rows that actually use it.
  let flushes := fun b n : Nat ↦ 4*(n/(4*b)) + min 4 (n%(4*b))
  let wideDot := fun b n : Nat ↦ 90000*n + 55000*flushes b n + 4350*(min n 4 - 1)
  checkSize "MP12 empty product" [0] (fun _ ↦ 0) fun n ↦ matrixDot n 4611686018427388039 false
  checkSize "MP12 scratch batches" [1,2,3,4,251,252,253]
    (fun n ↦ 23120*n + 18300*flushes 63 n) fun n ↦ matrixDot n p true
  checkSize "MP12 batches of 15" [1,59,60,61] (wideDot 15) fun n ↦
    matrixDot n 2305843009213693967 false
  checkSize "MP12 batches of 3" [1,8,9,11,12,13] (wideDot 3) fun n ↦
    matrixDot n 4611686018427388039 false
  checkSize "MP12 per-product reduction" [1,4,8]
    (fun n ↦ 148100*n + 4350*(min n 4 - 1)) fun n ↦ matrixDot n 18446744069414584321 false
  -- Include the sample writes, squares, cross terms and the reduction tree.
  checkSize "MP12 norm" [1,4,16] (fun n ↦ 12000+174000*n) fun n ↦ proposalNorm n false
  checkSize "MP12 two-component norm" [1,4,16] (fun n ↦ 32000+448000*n) fun n ↦
    proposalNorm n true
  -- Power-of-two steps are shifts. Other steps pay for one product with
  -- a five-bit bucket, including when a second random word is consumed.
  checkSize "MP12 ticket shift" [4,8,2^21,2^31] (fun _ ↦ 4500) ticket
  checkSize "MP12 ticket product" [7,2^15+3,2^31+3] (fun h ↦
    let w := max 5 (h.log2+1)
    4500+22*w*(w-1)) ticket
  checkSize "Rounding mask" [128,512,2304] (3 * ·) fun n ↦
    (coins n).fill.net.countNands
  checkSize "Directed squaring" [1,2,14] (30000000 * ·) fun n ↦
    (Trapdoor.Gates.Binary.power n true (coins 1152)).net.countNands
  checkSize "Cutoff squaring" [1,8,224] (4500000 * ·) fun n ↦
    (Trapdoor.Gates.squares n (coins 448)).net.countNands
  checkSize "Gaussian tick" [1,4,32] (fun n ↦ 90000+600*n) fun n ↦
    (GaussianSample.Nand.clock n 2 .fraction 1 (coins (8*(8*n))) (.constant _ 0)).net.countNands
  checkSize "Gaussian proposal" [0,1,2] (fun n ↦ if n = 0 then 0 else 55000000*(n+1)) gaussian
