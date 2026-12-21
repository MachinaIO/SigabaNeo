import PE.ExpLUT.Practical.Reliability.CalendarAssurance
import PE.ExpLUT.Practical.PackedSamplerChecks

/-! The active mask is computed from the same indexed white-noise triples as the signed queue. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Device
open PackedSampler FastWords FastTransform SpectralSampler
set_option maxRecDepth 3000

/-- Each lane owns a full column interval, including the inactive tail. -/
abbrev Starts := ℕ → ℕ
def white (l : List Packet) (j : Starts) : Slice :=
  fun t i => Window.bits l (j t+i*384) 1
def noise (l : List Packet) (j : Starts) : Slice :=
  fun t i => Window.bits l (j t+Job.seedCount*384+i*384) 1

variable (l : List Packet) (j : Starts) (t : ℕ)

theorem word (h : j t+B ≤ l.length) (i : Fin Job.seedCount) :
    Lookup.read (seedParams factors) l (j t+i.val*384) 128 =
      seedResult (white l j) t i.val := by
  have hw := (Signed.extent _ _ h).1
  have := i.isLt
  rw [Window.scalar _ Shape.white calendarInitialized.seed _ _ (by omega)]
  rfl

theorem active (h : j t+B ≤ l.length) :
    (Queued.seeds l (j t)).isSome = true ↔ live (white l j) t = true := by
  rw [Queued.seeds_eq,Job.seeds,Preflight.all,selected]
  simp only [word l j t h,Option.isSome_map]
  exact ⟨fun f i hi => f ⟨i,hi⟩,fun f i => f _ i.isLt⟩

theorem drawn (h : j t+B ≤ l.length) :
    Queued.seeds l (j t) =
      if live (white l j) t then some (sampleRow (white l j) t) else none := by
  split
  · rename_i ht
    rw [Queued.seeds_eq,Job.seeds]
    apply Batch.gathered.mpr
    intro i
    rw [word l j t h i]
    have hu := (selected _ _).mp ht i.val i.isLt
    simp only [sampleRow,seedsOf,seedVal]
    cases he : seedResult (white l j) t i.val with
    | none => rw [he] at hu;contradiction
    | some _ => rfl
  · rename_i ht
    have hn := mt (active l j t h).mp ht
    cases hw : Queued.seeds l (j t) with
    | none => rfl
    | some z => rw [hw] at hn;exact (hn rfl).elim

#print axioms drawn
end Device

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
