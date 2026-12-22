import SigabaNeoDSL.Tests.Examples
import SigabaNeo.Platform.Inspect
import SigabaNeoStd.Examples.RegevPKE.Submission
import SigabaNeoStd.Foundations.MerklePuzzle.Submission
import SigabaNeoStd.Foundations.OTP
import SigabaNeoStd.Foundations.PolyUHF
import SigabaNeoStd.Machines.ExecutionPath
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Loop

/-! Regression checks for charged execution and the complete DSL target. -/

-- Every public example is a closed theorem, even when its proof uses generic lemmas.
section
open SigabaNeo.Examples.RegevPKE SigabaNeo.MerklePuzzle.Submission
  SigabaNeo.Foundations.OTP SigabaNeo.Foundations.PolyUHF
example : Regev.target := Regev
example : MerklePuzzle.target := MerklePuzzle
example : LinearPad.target := LinearPad
example : ShannonPad.target := ShannonPad
example : PolynomialHash.target := PolynomialHash
example : PolynomialPUF.target := PolynomialPUF
end

-- Check the length schedule and the certified rate independently of the generated targets.
section
open SigabaNeo SigabaNeo.Foundations SigabaNeo.Foundations.OTP

private def padParams (κ : ℕ) : Cipher.Params :=
  { secBits := κ, keyLen := κ, msgLens := {κ} }

example : LinearShannon = ShannonCipher padParams [] := rfl
example : LinearCipher = Cipher padParams [] := rfl

example (a : ShannonCipher.Alg) :
    TightCost (ShannonPad.data.algCost a) (.polynomial 2 (by decide)) := by
  have h := ShannonPad.1.2 a
  cases a <;> exact h

example (a : Cipher.Alg) :
    TightCost (LinearPad.data.algCost a) (.polynomial 2 (by decide)) := by
  have h := LinearPad.1.2 a
  cases a <;> exact h
end

-- Both polynomial hashes use the full binary field at every positive index.
section
open SigabaNeo SigabaNeo.Foundations SigabaNeo.Foundations.PolyUHF

private def hashParams (puf : Bool) (κ : ℕ) : UHF.BoundParams where
  keyLen := if puf then 2 * max 1 κ else max 1 κ
  msgLens := (Finset.range (κ + 1)).image (fun i ↦ i * max 1 κ)
  digestLen := max 1 κ
  eps := ((κ + puf.toNat : ℕ) : ℚ) / 2 ^ max 1 κ

example : UniversalHash = EpsUHF (hashParams false) [] := rfl
example : PairwiseHash = EpsPUF (hashParams true) [] := rfl

example (puf : Bool) :
    Cslib.Crypto.Negligible (fun κ ↦ Real.toNNReal ((hashParams puf κ).eps : ℝ)) :=
  Binary.eps_negligible puf

example : (Binary.params false 0).msgLens = {0} ∧ (Binary.params true 0).digestLen = 1 ∧
    (Binary.params false 0).eps = 0 ∧ (Binary.params true 0).eps = 1 / 2 := by
  refine ⟨by decide, rfl, ?_⟩
  norm_num [Binary.params, Binary.width]
example : (Binary.params false 1).msgLens = {0, 1} ∧ (Binary.params true 1).eps = 1 := by
  refine ⟨by decide, ?_⟩
  norm_num [Binary.params, Binary.width]
example : (Binary.params false 3).msgLens = {0, 3, 6, 9} ∧
    (Binary.params false 3).eps = 3 / 8 ∧ (Binary.params true 3).eps = 1 / 2 := by
  refine ⟨by decide, ?_⟩
  norm_num [Binary.params, Binary.width]

example : TightCost (PolynomialHash.data.algCost .H) (.polynomial 6 (by decide)) :=
  PolynomialHash.1.2 .H
example : TightCost (PolynomialPUF.data.algCost .H) (.polynomial 6 (by decide)) :=
  PolynomialPUF.1.2 .H

-- Exercise the framed programs with a concrete basis of GF(8), α³ = α + 1.
-- In big-endian words, x = 110, the three blocks are 101, 001, 100 and the pad is 011.
private def gf8Mask := [false, true, true]
private def gf8Key := [true, true, false]
private def gf8Msg := [true, false, true, false, false, true, true, false, false]

open SigabaNeo.Tape

example (pw : List Bool) :
    Prog.run (Binary.program false gf8Mask).flat
      (inputStore 0 (encodeTuple [pw, gf8Key, gf8Msg])) 1 = encodeTuple [[true, false, false]] := by
  rw [Binary.run_program _ _ _ _ _ (by decide)]
  rfl

example (pw : List Bool) :
    Prog.run (Binary.program true gf8Mask).flat
      (inputStore 0 (encodeTuple [pw, gf8Key ++ [false, true, true], gf8Msg])) 1 =
        encodeTuple [[true, true, false]] := by
  rw [Binary.run_program _ _ _ _ _ (by decide)]
  rfl

example : Binary.digest false gf8Mask gf8Key [] = [false, false, true] := by decide
example : Binary.digest false gf8Mask gf8Key [false, false, false] = gf8Key := by decide
end

namespace SigabaNeo.Tests.Submission
open SigabaNeo.DSL SigabaNeo.DSL.Tests Cslib Turing MultiTapeMachine MultiTapePTM RepeatUntilBlank

-- A setting of type `ℕ → Type` takes the whole schedule. Type slots under `types`
-- still take an expression indexed by `κ`.
sigaba primitive Sized where
  slots
    tag : ℕ
    payload : ℕ → Type
  given (unary tag)
  algorithms
    Echo () → (word : Bits)
  requirement Good := Nonempty (payload tag)

sigaba assumption NoSettings where
  decision (real : Bool) :=
    send real

sigaba assumption ItsAlias where
  alias NoSettings

sigaba oracle EchoOracle where
  public algorithms
    Copy (x : Bits) → (answer : Bits)
  cost
    Copy := 0

sigaba problem SizedProblem : Sized where
  payload := fun n => Fin (n+1)
  tag := 2
  implementation := ?
  cost Echo := ?
  assumptions
    First := NoSettings
      strength growth(2 ^ κ)
    Second := ItsAlias
      strength growth(2 ^ κ)
  oracles
    FirstOracle := EchoOracle
    Configured := RandomOracle
      ℓ := fun _ => 32
    LastOracle := EchoOracle

example : SizedProblem.oracles.length = 3 := rfl
example : (SizedProblem.assumptions 1).H () = growth(2 ^ κ) := rfl

/-- Only one instruction can run, even with a clock of leading degree 54. -/
def early (n : ℕ) : Machine where
  tapes := 0
  states := 1
  time := n^54 + 1
  machine := {
    initial := 0
    tr := fun _ _ _ _ _ => .step (idle none) (fun _ => none) (fun _ => 0) }

theorem early_bound (n : ℕ) (c : Fin 0 × List Bool → ℕ) : (early n).pathCost c ≤ 1 := by
  apply Machine.pathCost_le
  intro x
  simp only [early,runOracle,MultiTapePTM.run,MultiTapePTM.runFrom_succ]
  refine (Machine.coin_cost c).bind (m := 0) fun _ => ?_
  cases n^54 with
  | zero => rw [MultiTapePTM.runFrom_zero]; exact .pure _ _
  | succ => rw [MultiTapePTM.runFrom_succ]; exact .pure _ _

def earlyImpl (n : ℕ) : Impl Example.sig where
  machine _ := early n
  deterministic _ _ _ _ _ _ := rfl

sigaba problem Fast : Example where
  Msg := Bool
  implementation := ?
  cost Echo := ?

sigaba submission Immediate : Fast where
  implementation := earlyImpl
  cost
    Echo := bounded
  Simple assumes nothing
  Other assumes nothing
  proof
    Simple := fun _ _ _ _ => trivial
    Other := fun _ _ _ _ => trivial
    cost Echo := by
      refine ⟨(early 0).descLen + 1, Filter.Eventually.of_forall fun n => ?_⟩
      exact ⟨Machine.executionCost_pos _ _,Nat.add_le_add_left (early_bound n _) _⟩

example : Submission.Goal Fast Fast.assumptions Immediate.data := Immediate
example : Immediate.data.Valid (Registry.initial Fast.assumptions) := Immediate.2
example (rate : Growth) : ¬ TightCost (Immediate.data.algCost .Echo) rate := by
  intro h
  obtain ⟨K,hK⟩ := (show CostRate.Matches (Immediate.data.algCost .Echo) ⊥ from
    Immediate.1.2 .Echo)
  exact h.not_bounded K (hK.mono fun _ hn => hn.2)

/-- A zero clock pays for the table alone. -/
example (A : Machine 1) (c : Fin 1 × List Bool → ℕ) :
    ({ A with time := 0 } : Machine 1).executionCost c = A.descLen := by
  have h : ({ A with time := 0 } : Machine 1).pathCost c ≤ 0 := by
    apply Machine.pathCost_le
    intro x
    simp only [runOracle,MultiTapePTM.run,MultiTapePTM.runFrom_zero]
    exact .pure _ _
  rw [Machine.executionCost, Nat.eq_zero_of_le_zero h, Nat.add_zero]
  rfl

/-- The first coin selects either one query followed by a halt, or a loop
with no queries. The latter reaches the four-step timeout. -/
abbrev splitRun : Machine 1 where
  tapes := 0
  states := 3
  time := 4
  machine := {
    initial := 0
    tr := fun q _ _ _ b =>
      if q = 0 ∧ b then .query 0 1
      else .step (idle (if q = 1 then none else some 2)) (fun _ => none) (fun _ => 0) }

private def price : Fin 1 × List Bool → ℕ := fun _ => 5

private theorem loop_bound {x : List Bool} (cfg : Config 0 Bool (Fin 3) (Fin 1) x)
    (hs : cfg.tapes.state = some 2) (n : ℕ) :
    Machine.PathCostLe price (splitRun.machine.runFrom
      (ProbOracleComp.sample (ProbComp.uniform Bool)) (fun i w => ProbOracleComp.query (i,w))
      n cfg) n := by
  induction n generalizing cfg with
  | zero => rw [MultiTapePTM.runFrom_zero]; exact .pure _ _
  | succ n ih =>
    rw [MultiTapePTM.runFrom_succ,hs]
    refine ((Machine.coin_cost price).bind (m := n) fun b => ?_).mono (by omega)
    simp only [splitRun,show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,
      false_and,ite_false]
    exact ih _ rfl

/-- The path maximum is 7. Adding the separate maxima 4 and 5 would give 9. -/
example : splitRun.pathCost price = 7 := by
  apply Nat.le_antisymm
  · apply Machine.pathCost_le
    intro x
    rw [runOracle,MultiTapePTM.run, show splitRun.time = 3+1 from rfl, MultiTapePTM.runFrom_succ]
    refine (Machine.coin_cost price).bind (m := 6) fun b => ?_
    cases b
    · exact (loop_bound _ rfl 3).mono (by decide)
    · have hq : Machine.PathCostLe price (ProbOracleComp.query (0,[])) 5 :=
        OracleComp.IsCostBounded.query (Sum.inr (0,[]))
      refine hq.bind (m := 1) fun r => ?_
      rw [MultiTapePTM.runFrom_succ]
      refine (Machine.coin_cost price).bind (m := 0) fun b => ?_
      simp only [splitRun, show (1 : Fin 3) ≠ 0 by decide, false_and, ite_false,
        ite_true, MultiTapePTM.runFrom_succ]
      exact .pure _ _
  · have h := splitRun.pathCost_spec price []
    rw [runOracle,MultiTapePTM.run, show splitRun.time = 3+1 from rfl, MultiTapePTM.runFrom_succ] at h
    obtain ⟨_,h⟩ := Tape.Trace.afterCoin h true
    obtain ⟨h₁,h₂⟩ := Tape.Trace.afterReply h []
    rw [MultiTapePTM.runFrom_succ] at h₂
    obtain ⟨h₃,_⟩ := Tape.Trace.afterCoin h₂ false
    simp only [price] at h₁ h₃
    omega

end SigabaNeo.Tests.Submission

-- The platform must see the same submission, with one premise, through the new target.
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  liftTermElabM do
    let decl ← getConstInfo ``SigabaNeo.Examples.RegevPKE.Regev.target
    let some j ← SigabaNeo.Platform.Inspect.inspectProp decl.name decl.value?.get!
      | throwError "unrecognized submission target"
    unless (j.getObjValAs? String "claim_kind").toOption == some "submission" &&
        (j.getObjValAs? String "submission").toOption == some "SigabaNeo.Examples.RegevPKE.Regev.data" do
      throwError "unexpected submission metadata"
    let .ok ps := j.getObjValAs? (Array Json) "premises"
      | throwError "missing premise metadata"
    unless ps.size == 1 do throwError "expected exactly the IND-CPA premise"
