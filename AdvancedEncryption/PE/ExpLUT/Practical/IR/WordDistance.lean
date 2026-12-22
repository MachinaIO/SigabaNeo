import PE.ExpLUT.Practical.IR.WordMeasure

/-! Full transcript comparison for all reservation policies, including unauthorized inputs and abort. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Word
open _root_.ExpLUT.LDL

open SpectralSampler Correctness
open Reliability.CalendarTape
variable {P : Profile p} (H : FinitePE.Fits p) (z : Initialized P factors) (m : Template)
  (q : Settings P) (h : Eval.Two p) (init : ℕ → Buffer)

open Cslib.Probability SigabaNeo SigabaNeo.Tape.Reject
open Reliability AnchorTail ConcreteSpectral
variable [NeZero p.q] {s e a d : ℝ}

def extensionLaw (p : Params) [NeZero p.q] : Template → PMF (Option (Key p))
  | .plain => (extensionDraw p factors).law
  | .indexed a n => extLaw p a n
  | .retry a _ => extLaw p a 4

def attempts : Template → Option ℕ
  | .retry _ n => some n
  | _ => none

theorem distance (ok : Word.Certified q)
    (cover : ∀ T, Source.Admitted P T s → q.accepts T = true)
    (fee : Fees P (generated P factors z) s e a d) :
    Compared H (installation H z m q h init) P (extensionLaw p m) (attempts m) d := by
  have c : e ≤ multiplier e := by unfold multiplier; linarith [fee.e0]
  cases m with
  | plain =>
    refine compare H z .plain q h init ok cover fee _ e fee.e0 c ?_
    intro F K T ha
    rw [show body H z .plain = original H P factors (generated P factors z) from rfl,original_exact]
    exact all_columns T (fun _ _ => fee.within _ ha) _ F K
  | indexed kind n =>
    refine compare H z (.indexed kind n) q h init ok cover fee _ e fee.e0 c ?_
    intro F K T ha
    rw [show body H z (.indexed kind n) =
      Correctness.indexed H P (generated P factors z) kind n from rfl,indexed_exact]
    exact all_columns T (fun _ _ => fee.within _ ha) _ F K
  | retry kind n =>
    refine compare H z (.retry kind n) q h init ok cover fee _ (multiplier e)
      (fee.e0.trans c) le_rfl ?_
    intro F K T ha
    rw [show body H z (.retry kind n) =
      retried H P (generated P factors z) kind n from rfl,retried_exact]
    exact retried_tv fee.within fee.e0 T ha (fee.reliable T ha) _ _ F K

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
