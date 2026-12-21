import VerifiedGate.Driver
import PE.ExpLUT.Practical.Reliability.Restart

/-! Whole-run replay on disjoint finite tapes. -/
namespace VerifiedGate
open Lachesis Lachesis.Front
open AdvancedEncryption.ExpLUT.Practical
open AdvancedEncryption.ExpLUT.Practical.CoinLoader
open SigabaNeo Cslib
open Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Reliability
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

def retain (t : _root_.ExpLUT.Transcript) : Option Core.Transcript :=
  Restart.keep (t.setup,t.keyGen,t.enc,t.dec)

/-- Opt-in whole-run restarts. Every element includes a fresh Setup
allocation. This is only usable before publishing the first master. -/
def retryM {M : Type → Type} [Monad M] (send : Packet → M Nat)
    (B : Bundle) (i : _root_.ExpLUT.Inputs) :
    List _root_.ExpLUT.Coins → M (Option Core.Transcript)
  | [] => pure none
  | c :: cs => do
    let z ← pipeline send B i c
    match retain z with
    | some t => pure (some t)
    | none => retryM send B i cs

def runTrials (driver : System.FilePath) (B : Bundle) (i : _root_.ExpLUT.Inputs)
    (cs : List _root_.ExpLUT.Coins) := withDriver driver fun send => retryM send B i cs

noncomputable section
variable {p : Params} {C : Core p} (G : Correctness.Gates C)
    (a : Address) (w : Core.Wiring) (hw : w.Valid C)

def coinBlocks (C : Core p) {r : ℕ} (f : Fin r → BitString C.tapeLength) :=
  List.ofFn fun i => C.coins (List.ofFn (f i))

include hw

theorem attempts (r : ℕ) (f : Fin r → BitString C.tapeLength)
    (y : Option Core.Transcript) :
    retryM (executeAt a) (bundle G) w.inputs (coinBlocks C f) y ↔
      y = Extension.first r (fun i => Restart.attempt C w (f i)) := by
  induction r with
  | zero => simp only [coinBlocks,List.ofFn_zero,retryM,Extension.first]; rfl
  | succ r ih =>
    let t := List.ofFn (f 0)
    let next := fun i : Fin r => f i.succ
    have ht : t.length = C.tapeLength := List.length_ofFn
    rw [coinBlocks,List.ofFn_succ,retryM,Extension.first]
    change (∃ z, pipeline (executeAt a) (bundle G) w.inputs (C.coins t) z ∧
      ((match retain z with
        | some b => pure (some b)
        | none => retryM (executeAt a) (bundle G) w.inputs (coinBlocks C next)) :
          Outcomes (Option Core.Transcript)) y) ↔ _
    simp only [exact_execution G w hw a t ht,exists_eq_left]
    have step : retain (Core.record (C.transcript w t)) = Restart.attempt C w (f 0) := rfl
    rw [step]
    cases he : Restart.attempt C w (f 0) with
    | none => exact ih next
    | some z => rfl

theorem trials (r : ℕ) (tape : BitString (r*C.tapeLength)) (y : Option Core.Transcript) :
    retryM (executeAt a) (bundle G) w.inputs (coinBlocks C (BitString.block tape)) y ↔
      y = Restart.run C w r tape :=
  attempts G a w hw r (BitString.block tape) y

/-- The PMF of first results is determined by the actual launch semantics.
The callback may return any admitted execution on each call. -/
theorem trial_law (r : ℕ)
    (out : BitString (r*C.tapeLength) → Option Core.Transcript)
    (ho : ∀ t, retryM (executeAt a) (bundle G) w.inputs
      (coinBlocks C (BitString.block t)) (out t)) :
    (PMF.uniformOfFintype (BitString (r*C.tapeLength))).map out =
      Extension.retry (Restart.trial C w) r := by
  rw [← Restart.fair C w hw r]
  exact congrArg (PMF.map · _) (funext fun t => (trials G a w hw r t _).mp (ho t))

#print axioms trials
#print axioms trial_law
end

end VerifiedGate
