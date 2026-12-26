import SigabaNeoStd.Examples.Regev.ReductionSim
import SigabaNeoStd.Examples.Regev.ReductionParse
import SigabaNeoStd.Examples.Regev.ReductionExpand

/-!
# The state of the reduction: shared definitions

The definitions every part of the proof of `Efficient` builds on:

* `Red.HB`, `Red.HA O`: the handlers of the reduction's run (fair coins, no oracle) and of the
  adversary's run against the stateful oracle `O` (fair coins, `O` on the channels `0..4`), in the
  monads `NB` and `NA` of `SigabaNeoStd.Examples.Regev.ReductionSim`;
* `Red.E C p ρ il st`: the reduction's own part of the store, which encodes the state `st` of the
  simulated game (the table of the random oracle in slots, the challenge flag), the instance `p`,
  the seed `ρ`, and the length `il` the setup wrote for the adversary's input regions; every scratch
  buffer is zero;
* `Red.Good C`, `Red.tableLen`: the states the encoding is faithful for, and the measure of the
  table that `Sim` bounds;
* `Red.ilOf`: the value of `il` the setup leaves.
-/

namespace SigabaNeo.Examples.Regev.Red

open SigabaNeo.Graph Cslib
open RegevPKE (Public rows dim width matrixBits)

/-! ### Handlers -/

/-- The reduction's handler: fair coins, and no oracle (it has no channel). -/
noncomputable def HB : Handler NB where
  coins n := OptionT.lift (ProbComp.eval (Program.coins n))
  oracle _ _ _ := failure

/-- The adversary's handler against the stateful oracle `O`: fair coins, and the query of channel
`i < 5` answered by `O`, as `Program.handler` under `ProbOracleComp.runWith O`. -/
noncomputable def HA (O : Fin 5 × List Bool → StateT SimState PMF (List Bool)) : Handler NA where
  coins n := liftB (OptionT.lift (ProbComp.eval (Program.coins n)))
  oracle o ins outs :=
    match o.toNat? with
    | some i =>
      if h : i < 5 then do
        let a ← (OptionT.lift (O (⟨i, h⟩, Program.wordOf ins)) : NA (List Bool))
        pure (Program.wordIn outs a)
      else failure
    | none => failure

theorem HA_coins (O : Fin 5 × List Bool → StateT SimState PMF (List Bool)) (k : ℕ) :
    (HA O).coins k = liftB (HB.coins k) := rfl

/-! ### The encoding of the state -/

section Encoding

variable (C : Consts)

/-- Slot `i` of the keys: the key's bits, padded to `L`. -/
def slotKey (t : List (List Bool × List Bool)) (i : ℕ) : List ℕ :=
  match t[i]? with
  | some e => fit C.L (bitsToNats e.1)
  | none => List.replicate C.L 0

/-- Slot `i` of the lengths of the keys. -/
def slotLen (t : List (List Bool × List Bool)) (i : ℕ) : ℕ :=
  match t[i]? with
  | some e => e.1.length
  | none => 0

/-- Slot `i` of the values: the value's bits, padded to `V`. -/
def slotVal (t : List (List Bool × List Bool)) (i : ℕ) : List ℕ :=
  match t[i]? with
  | some e => fit C.V (bitsToNats e.2)
  | none => List.replicate C.V 0

/-- The contents of the reduction's own buffer `name` (`none`: zero). -/
def ownVal (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il : ℕ) (st : SimState)
    (name : String) : Option (List ℕ) :=
  if name = "r.x" then
    some ((Program.wordIn [(C.Nx, 1), (1, C.W)] (RegevPKE.instanceWord p)).getD 0 [])
  else if name = "r.xl" then
    some ((Program.wordIn [(C.Nx, 1), (1, C.W)] (RegevPKE.instanceWord p)).getD 1 [])
  else if name = "r.A" then some (matEntries p.1)
  else if name = "r.b" then some ((List.ofFn p.2).map ZMod.val)
  else if name = "r.pk" then some (bitsToNats (pkWord ρ p.2))
  else if name = "r.bit" then some [C.bit.toNat]
  else if name = "r.used" then some [st.used.toNat]
  else if name = "r.keys" then some ((List.range C.Q).flatMap (slotKey C st.table))
  else if name = "r.lens" then some ((List.range C.Q).map (slotLen st.table))
  else if name = "r.vals" then some ((List.range C.Q).flatMap (slotVal C st.table))
  else if name = "r.cnt" then some [st.table.length]
  else if name = "r.Vn" then some [C.V]
  else if name = "r.PKn" then some [C.PK]
  else if name = "r.CTn" then some [C.CT]
  else if name = "r.in" then some (List.replicate C.κ 1)
  else if name = "r.inl" then some [C.κ]
  else if name = "r.il" then some [il]
  else none

/-- The reduction's own part of the store, in the order of its buffers. -/
def E (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il : ℕ) (st : SimState) :
    Store :=
  (ownBuffers C C.κ).map fun b =>
    (b.name, match ownVal C p ρ il st b.name with
      | some v => v.toArray
      | none => Array.replicate (b.length.eval 0 fun _ => 0) 0)

/-- The states the encoding is faithful for: keys fit their slots, values have `V` bits. -/
def Good (st : SimState) : Prop := ∀ e ∈ st.table, e.1.length ≤ C.L ∧ e.2.length = C.V

end Encoding

/-- The measure of the table bounded by `Sim`. -/
def tableLen (st : SimState) : ℕ := st.table.length

/-- The length the setup writes into the regions of the adversary's input after the first. -/
def ilOf (ins : List String) (shapes : List (ℕ × ℕ)) (inpLen : ℕ) : ℕ :=
  match ins.zip shapes with
  | [] => 0
  | (_, (n0, w0)) :: _ => min inpLen (n0 * w0)

/-- The widths of lengths and counters hold every constant of the reduction. -/
def WideEnough (C : Consts) : Prop :=
  C.L + C.Q + C.Lans + C.Nx + C.κ + C.Z < 2 ^ C.W

/-! ### The three parts of the proof

Each is proved in its own module and assembled in `SigabaNeoStd.Examples.Regev.Reduction`. -/

/-- The input arrays of the adversary's algorithm `a` at `κ`. -/
def advInputs (A : Implementation) (kA κ : ℕ) (a : Algorithm) : List (Array ℕ) :=
  (Program.wordIn (Program.shapes A kA a.inputs) (input κ)).map List.toArray

/-- The input arrays of the reduction on the instance `p`. -/
def redInputs (C : Consts) (p : Public (rows C.κ) (dim C.κ) (width C.κ)) : List (Array ℕ) :=
  (Program.wordIn [(C.Nx, 1), (1, C.W)] (RegevPKE.instanceWord p)).map List.toArray

/-- Part 1 (`SigabaNeoStd.Examples.Regev.ReductionOracle`): every replaced oracle node simulates
the adversary's oracle node against the simulated game. -/
def OracleGoal : Prop :=
  ∀ (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm)
    (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il Lq : ℕ),
    WideEnough C → Lq ≤ C.L → ρ.length = C.κ →
    OracleSim A (rgraph C A kA a) kA (handle C (jv A)) (E C p ρ il)
      (HA (simHandler C.κ C.bit p ρ)) HB (Good C) tableLen C.Q Lq

/-- Part 2 (`SigabaNeoStd.Examples.Regev.ReductionSetup`): the setup decodes the instance, draws
the seed, and leaves the encoding of the initial game state followed by the adversary's initial
store. -/
def SetupGoal : Prop :=
  ∀ (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm)
    (p : Public (rows C.κ) (dim C.κ) (width C.κ)),
    WideEnough C → C.κ ≤ C.L → 1 ≤ C.Q →
    A.inputsFit kA a.inputs (advInputs A kA C.κ a) = true →
    Node.run (rgraph C A kA a) kA HB (setup C A (jv A) a.inputs (Program.shapes A kA a.inputs))
        ((rgraph C A kA a).sizeEnv kA)
        ((rgraph C A kA a).initStore kA ["r.x", "r.xl"] (redInputs C p)) =
      (OptionT.lift (seedLaw C.κ) : NB (List Bool)) >>= fun ρ =>
        pure (encS (E C p ρ (ilOf a.inputs (Program.shapes A kA a.inputs) C.κ))
          { table := [(ρ, matWord p.1)] } (A.initStore kA a.inputs (advInputs A kA C.κ a)))

/-- Part 3 (`SigabaNeoStd.Examples.Regev.ReductionCostBound`): the reduction costs at most a
polynomial in `κ` and the adversary's cost, of degree at most `20` in the latter. -/
def CostGoal : Prop :=
  ∃ c d e : ℕ, e ≤ 20 ∧ ∀ (κ : ℕ) (A : Program 5) (b : Bool),
    (reduction κ A b).cost ≤ c * (κ + 1) ^ d * (A.cost + 1) ^ e

end SigabaNeo.Examples.Regev.Red
