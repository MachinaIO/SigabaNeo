import PE.ExpLUT.Practical.Reliability.CalendarFixtureRun

/-! Specialize generated lane execution to 128 native words, 128 CDT triples, and the full five-reservation extension. -/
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
open Bus Bus.Scalar IntegerTable
set_option maxRecDepth 3200

variable {r offset n : ℕ} {s : Domain} (ids : Ids) {α β : Type}

theorem once (ha : (Region.unit offset n).Fits (limit r s)) (i : Fin n)
    (f : UInt64 → Option α) (accept : α → Option β) :
    jobs r ids (ordinary s offset 1 n) i (readOne f accept) 128 0 0 =
      some (((List.range 128).findSome? fun t =>
        f (Uniform.atWord (Bus.stage (service r ids).view s) (offset+i.val*128) t)).bind accept) := by
  have hr : (ordinary s offset 1 n).Fits r :=
    ordinary_fits ((Region.unit_fits _ _ _).mp ha) (by decide)
  have he := bounded ids hr i.isLt (uniform_job f accept)
  rw [control_eq,Batch.commit_eq] at he
  exact he.trans (congrArg some (congrArg (fun a => Option.bind a accept) (Batch.uniform _)))

theorem cdt (ha : (Region.triple offset n).Fits (limit r s)) (i : Fin n)
    (A : Parameters) (hA : Lookup.Sized A) (hf : A.factors = factors) (accept : ℤ → Option β) :
    jobs r ids (ordinary s offset 3 n) i (readGaussian A accept) 128 0 0 =
      some ((Lookup.read A (Bus.stage (service r ids).view s) (offset+i.val*384) 128).bind accept) := by
  have hr : (ordinary s offset 3 n).Fits r :=
    ordinary_fits ((Region.triple_fits _ _ _).mp ha) (by decide)
  have he := bounded ids hr i.isLt (gaussian_job A hA hf accept)
  rw [control_eq,Batch.commit_eq,
    Batch.scalar_at _ _ _ (show 0+128*(ordinary s offset 3 n).candidates=128 from rfl)] at he
  simp only [Batch.seek,Nat.zero_add] at he
  exact he

theorem extension (r : ℕ) {j count : ℕ} (hj : j+count ≤ 699196)
    (i : Fin (count*32768)) :
    jobs r ids (five r j count) i (readGaussian Cursor.spec accepted) 640 0 0 =
      some (Cursor.tryFive r (Bus.stage (service r ids).view .key) (Region.slotAt hj i)).join := by
  have he := bounded ids (five_fits r (by have := i.isLt; omega : 0<count) hj) i.isLt
    (five_job r _ (by rw [stage_length];exact le_rfl) hj i)
  rw [controls] at he
  exact he.trans (congrArg some (Batch.extension_slot r _ _))

#print axioms once
#print axioms cdt
#print axioms extension

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
