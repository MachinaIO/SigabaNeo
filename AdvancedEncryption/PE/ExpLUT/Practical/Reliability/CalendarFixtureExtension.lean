import PE.ExpLUT.Practical.Reliability.CalendarFixtureGPV

/-! All generated extension slices and replays agree on shared words. A failed draw prevents the tile from being published. -/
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
open Bus Bus.Scalar
set_option maxRecDepth 3200

/-- One call of a generated extension slice. Ranks, DC slots, identities
and output rows use the same code with different starting polynomials. -/
def reserve (r : ℕ) (ids : Ids) (j count : ℕ) (i : Fin (count*32768)) :=
  jobs r ids (five r j count) i (readGaussian Cursor.spec accepted) 640 0 0

def allSlots (i : Fin Cursor.slotCount) : Fin (699196*32768) :=
  Fin.cast Region.slot_layout i

theorem slot (i : Fin Cursor.slotCount) :
    Region.slotAt (j:=0) (count:=699196) (by decide) (allSlots i) = i := by
  apply Fin.ext
  rw [Region.slotAt,allSlots,Fin.val_mk,Fin.val_cast,Nat.zero_mul,zero_add]

variable (r : ℕ) (ids : Ids)

def drawExtra (i : Fin Cursor.slotCount) := reserve r ids 0 699196 (allSlots i)

theorem drawExtra_eq (i : Fin Cursor.slotCount) :
    drawExtra r ids i =
      some (Cursor.tryFive r (Bus.stage (service r ids).view .key) i).join := by
  rw [drawExtra,reserve,extension ids r (by decide : 0+699196≤699196),slot]

theorem actual_slice {j count : ℕ} (h : j+count ≤ 699196) (i : Fin (count*32768)) :
    reserve r ids j count i = drawExtra r ids (Region.slotAt h i) := by
  rw [drawExtra_eq,reserve,extension ids r h]

/-- Logical view of all successful calls, without allocating a new launch
or simultaneous buffer spanning the entire extension. -/
def samples := gather fun i => (drawExtra r ids i).join

theorem samples_eq : samples r ids = Block.sample r (Bus.stage (service r ids).view .key) := by
  rw [samples,Block.sample_eq]
  refine congrArg gather (funext fun i => ?_)
  rw [drawExtra_eq,Option.join_some]

theorem released {j count : ℕ} (h : j+count ≤ 699196)
    (cut : Fin (count*32768) → Bool) (flags values : List (Fin (count*32768)))
    (mem : Fin (count*32768) → ℤ) (hf : ∀ i, i ∈ flags) (hv : ∀ i, i ∈ values) :
    Flags.output cut (fun i => (reserve r ids j count i).join) flags values mem =
      gather fun i => (Cursor.tryFive r (Bus.stage (service r ids).view .key)
        (Region.slotAt h i)).join :=
  Flags.recover cut (reserve r ids j count) _ flags values mem hf hv (extension ids r h)

#print axioms drawExtra_eq
#print axioms actual_slice
#print axioms samples_eq
#print axioms released

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
