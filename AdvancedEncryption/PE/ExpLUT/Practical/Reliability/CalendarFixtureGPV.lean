import PE.ExpLUT.Practical.Reliability.CalendarFixturePublication

/-! Recover the entire 491,520-lane paired sample and feed the generated payload into the signed lift and device equation. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
set_option autoImplicit false
namespace Fixture
open Bus
set_option maxRecDepth 3200

namespace Flags
variable {ι α : Type} [DecidableEq ι] [Fintype ι]

theorem recover (cut : ι → Bool) (f : ι → Option (Option α)) (result : ι → Option α)
    (flags values : List ι) (mem : ι → α)
    (hf : ∀ i, i ∈ flags) (hv : ∀ i, i ∈ values)
    (he : ∀ i, f i = some (result i)) :
    output cut (fun i => (f i).join) flags values mem = gather result := by
  rw [finished cut _ _ _ _ hf hv]
  exact congrArg gather (funext fun i => by rw [he];rfl)

end Flags

variable {r : ℕ} (ids : Ids) (row : Fin 256) (t : Fin r) (v : Compact.R calendar)

def pairBatch (r : ℕ) (ids : Ids) (j : ℕ) (v : Compact.R calendar)
    (flags values : List Twin.Lane) (mem : Twin.Lane → Twin.Z) :=
  Flags.output (fun _ => false)
    (fun i => (paired r ids j i v 256 0 0).join) flags values mem

theorem pairBatch_eq (flags values : List Twin.Lane) (mem : Twin.Lane → Twin.Z)
    (hf : ∀ i, i ∈ flags) (hv : ∀ i, i ∈ values) :
    let j := columnBase r row t+Job.firstPart*384
    pairBatch r ids j v flags values mem =
      Twin.rows (Bus.stage (service r ids).view .key) v j := by
  dsimp only
  rw [Twin.rows_eq,Twin.calls]
  exact Flags.recover (fun _ => false)
    (fun i => paired r ids (columnBase r row t+Job.firstPart*384) i v 256 0 0) _
    flags values mem hf hv (fun i => by rw [Twin.run]; exact gpv ids i v row t)

variable (K : PK calendar) (T : Trap calendar) (Y : PackedRing.Memory)

def endRow (r : ℕ) (ids : Ids) (j : ℕ) (K : PK calendar) (T : Trap calendar)
    (Y : PackedRing.Memory) (x : PackedRing.AnchorInt) :=
  let g := Block.download false (Block.residual K Y x)
  let z := pairBatch r ids (j+Job.firstPart*384) g Twin.order Twin.order (fun _ => (0,0))
  (z.map (fun u => Signed.lift T x (Signed.digits g u))).bind (Block.screen K Y)

theorem finish_eq (x : PackedRing.AnchorInt) :
    endRow r ids (columnBase r row t) K T Y x =
      Block.finish (Bus.stage (service r ids).view .key) (columnBase r row t) K T Y x := by
  have hh := pairBatch_eq ids row t (Block.download false (Block.residual K Y x))
    _ _ (fun _ => (0,0)) Twin.cover Twin.cover
  dsimp only at hh
  rw [endRow,hh]
  rfl

#print axioms pairBatch_eq
#print axioms finish_eq

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
