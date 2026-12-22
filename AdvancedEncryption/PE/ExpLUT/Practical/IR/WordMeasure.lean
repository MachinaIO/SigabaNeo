import PE.ExpLUT.Practical.IR.WordTranscript
import PE.ExpLUT.Practical.Reliability.ConcreteJoint

/-! Transfer key laws on admitted inputs. A failed admission is counted once in each joint estimate. -/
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
variable {s e a d : ℝ}

theorem conditional_law (B : KeyBody p factors) (F : FinitePE.BP p) (K : PK p) (T : Trap p)
    (pass : q.accepts T = true) :
    rawLaw (Call.restricted (fun U => q.accepts U = true) B) F K T = rawLaw B F K T := by
  have same : (fun u => Call.onInput (q.accepts T = true) (B.run F K T u)) = B.run F K T :=
    funext fun _ => Call.allow pass
  exact congrArg (PMF.map · (fair B.bits)) same

theorem limit (ok : Word.Certified q) (F : FinitePE.BP p) (x : Attr p) (b : Bool)
    (cover : ∀ T, Source.Admitted P T s → q.accepts T = true)
    (ht : p.sigmaT = trapdoorStdDev) (hn : p.mBar*p.tau*p.n ≤ 265*30*32768)
    (hs : p.sigmaChi = 0 ∨ p.sigmaChi = chi) (mar : Safe p) (auth : F.result x = 0)
    {δ ε : ℝ≥0∞}
    (k : ∀ K T, Source.Admitted P T s → keyRisk (body H z m) F K T ≤ δ)
    (rest : setupLaw p none + (δ + encRisk p) ≤ ε) :
    failed H F x b (installation H z m q h init) ≤ Reliability.budget P s + ε := by
  rw [installed H z m q h init ok]
  refine total H _ F x b P s ht hn hs mar auth ?_ rest
  intro K T ha
  change rawLaw _ F K T none ≤ _
  rw [conditional_law _ _ _ _ _ (cover T ha)]
  exact k K T ha

/-- A common successful setup has exactly the same key distribution.
The coupling charges the excluded trapdoors only once. -/
theorem compare [NeZero p.q] (ok : Word.Certified q)
    (cover : ∀ T, Source.Admitted P T s → q.accepts T = true)
    (fee : Fees P (generated P factors z) s e a d)
    (ref : KeyLaw p) (t : ℝ) (pos : 0 ≤ t) (cost : t ≤ multiplier e)
    (agree : ∀ F K T, Source.Admitted P T s → CloseTo
      (rawLaw (body H z m) F K T) (ref F K T) (p.W * ENNReal.ofReal t))
    (F : FinitePE.BP p) (x : Attr p) (b : Bool) :
    let c := installation H z m q h init
    CloseTo (c.tmJoint (wiring H F x b)) (withKeys H c F x b ref) (ENNReal.ofReal d) := by
  rw [installed H z m q h init ok]
  refine (issuance H _ F x b P s _ (p.W * ENNReal.ofReal t) fee.ht fee.hn ?_).mono
    (fee.bound pos cost)
  intro K T ha
  rw [conditional_law _ _ _ _ _ (cover T ha)]
  exact agree F K T ha

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
