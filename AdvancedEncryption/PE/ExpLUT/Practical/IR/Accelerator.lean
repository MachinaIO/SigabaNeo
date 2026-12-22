import PE.ExpLUT.Practical.IR.DeviceDec
import PE.ExpLUT.Practical.IR.Lowering

/-! Lowered calendar graph with immutable public evaluations, shared sampler factors and packed decryption. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Accelerator
open ExpLUTIR.Micro

open Reliability Reliability.CalendarTape Block
open Backend

variable (K : PK calendar) (F : FinitePE.BP calendar)

/-- Substitute the actual cache at the two evaluation nodes. The
rest of the decryption program runs on packed NTT buffers. -/
def online (z : Mat calendar × Eval.Log F) : Interpreter Tiles.model
  | .evalPK,_ => some z.1
  | .evalCT,x => some (Eval.use calendarTwo K x.2.1 F z.2)
  | o,x => Tiles.dispatch o x

def read (z : Mat calendar × Eval.Log F) (k : Key calendar) (C : CT calendar) :=
  call (s:=.dec) (online K F z) (program .dec) ((K,k,C),F)

/-- Expose only the operation boundaries, so a cache rewrite never
needs to normalize a transform or a packed memory. -/
theorem dec_form {m : Model} (v : Interpreter m) (x : m.Value Ty.decIn) :
    call (s:=.dec) v (program .dec) x =
      (v .evalPK (x.1.1,x.2)).bind fun y =>
      (v .evalCT (x.1.1,x.1.2.2,x.2)).bind fun z =>
      (v .extendCT (x.1.1,x.1.2.2,y,z)).bind fun a =>
      (v .inner (x.1.1,x.1.2.2,x.1.2.1,a)).bind fun b =>
      (v .decode b).bind some := rfl

theorem agree {m : Model} (v u : Interpreter m) (x : m.Value Ty.decIn)
    (p : v .evalPK (x.1.1,x.2) = u .evalPK (x.1.1,x.2))
    (q : v .evalCT (x.1.1,x.1.2.2,x.2) = u .evalCT (x.1.1,x.1.2.2,x.2))
    (r : v .extendCT = u .extendCT) (i : v .inner = u .inner) (d : v .decode = u .decode) :
    call (s:=.dec) v (program .dec) x = call (s:=.dec) u (program .dec) x := by
  refine (dec_form v x).trans (Eq.trans ?_ (dec_form u x).symm)
  rw [p,q,r,i,d]

theorem read_exact (c : Config calendar) (k : Key calendar) (C : CT calendar) :
    read K F (freeze calendarTwo K F) k C = some (decrypt c.fit K F k C) := by
  let u := online K F (freeze calendarTwo K F)
  have a : u .evalPK (K,F) = Tiles.dispatch .evalPK (K,F) :=
    congrArg some (freeze_eq calendarTwo K F)
  have b : u .evalCT (K,C,F) = Tiles.dispatch .evalCT (K,C,F) :=
    congrArg some (consume_eq calendarTwo K F C)
  exact (agree (m:=Tiles.model) u Tiles.dispatch ((K,k,C),F) a b rfl rfl rfl).trans
    (Tiles.result c K C k F)

variable (c : Config calendar)

def run : (s : ExpLUTIR.Stage) → Value calendar s.input → List Bool → Option (Value calendar s.output)
  | .dec,((L,k,C),G),_ => read L G (freeze calendarTwo L G) k C
  | s,x,w => Backend.run calendarTwo c s x w

theorem run_eq : run c = execute c := by
  funext s x w
  cases s with
  | setup | enc => rfl
  | keyGen => exact issue_eq calendarTwo x.1.1 x.2 c w x.1.2
  | dec =>
    exact (read_exact x.1.1 x.2 c x.1.2.1 x.1.2.2).trans
      (dec_exact c w x.1.1 x.2 x.1.2.1 x.1.2.2).symm

def stage (s : ExpLUTIR.Stage) :=
  FinitePE.stage (inCodec c.fit s) (outCodec c.fit s) (c.bits s) (run c s)

def engine : Core calendar where
  setup := stage c .setup
  keyGen := stage c .keyGen
  enc := stage c .enc
  dec := stage c .dec
  deterministic := rfl

theorem engine_eq : engine c = machine c := by
  unfold engine stage
  rw [run_eq]
  rfl

theorem source_engine (g : Bool) (r : ℕ) (w : Core.Wiring) (t : List Bool) :
    sourceRun (calendarFFT g r) source w t =
      some ((engine (calendarFFT g r)).transcript w t) := by
  rw [engine_eq,source_exact _ source_supported]

theorem fft (g : Bool) (r : ℕ) : engine (calendarFFT g r) =
    if g then Call.machine Call.admissible r else RadixTwo.calendarProtocol r := by
  rw [engine_eq,fast_eq]
end Accelerator

end
end AdvancedEncryption.ExpLUT.Practical.IR
