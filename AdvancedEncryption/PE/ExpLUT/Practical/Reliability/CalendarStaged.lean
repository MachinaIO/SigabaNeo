import PE.ExpLUT.Practical.Reliability.CalendarGather
import PE.ExpLUT.Practical.Reliability.CalendarColumn

/-! Active white and rounding queues and the paired GPV launch refine a complete physical column. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Queued
open SpectralSampler FastTransform FastWords
set_option maxRecDepth 2600

variable (l : List Packet) (j : ℕ) (I : Input calendar)

def seeds :=
  Batch.gaussian (Equiv.refl (Fin Job.seedCount)) (fun _ => seedParams weightWords) l
    (fun i => j+i.val*384)
    (fun z => some (z : ZMod (2*calendarProfile.seedCut+1)))

theorem seeds_eq : seeds l j = Job.seeds calendarProfile l j := by
  rw [seeds,Batch.gaussian_eq,weights_loaded.2]
  exact Batch.apply_map _ _

theorem seed_support (h : j+Job.seedCount*384 ≤ l.length)
    {x : Seeds calendarProfile} (hx : seeds l j = some x) (i : Fin Job.seedCount) :
    Lookup.read (seedParams factors) l (j+i.val*384) 128 = some (x i).valMinAbs ∧
      |(x i).valMinAbs| ≤ 24*2^48 := by
  rw [seeds_eq] at hx
  have ht := GeneratedKey.gather_at _ hx i
  obtain ⟨y,hy,he⟩ := Option.map_eq_some_iff.mp ht
  have hi : j+i.val*384+384 ≤ l.length := by
    have := i.isLt
    omega
  obtain ⟨h₁,h₂⟩ := seed_cast calendar_geometry (z := y)
    (Checked.reached (white_table calendarInitialized) hi hy)
  rw [← he,h₁]
  exact ⟨hy,h₂⟩

def rounding (x : Seeds calendarProfile) :=
  Batch.gaussian (FiniteSampler.coordinateOrder calendar)
    (fun i => roundParams calendarProfile weightWords
      (flatCenters 14 calendarBytes I calendarProfile x i)) l
    (fun i => j+(FiniteSampler.coordinateOrder calendar i).val*384)
    (fun z => some (z : ZMod calendar.q))

theorem rounding_eq (x : Seeds calendarProfile) :
    rounding l j I x = Job.flatRounding l j I x := by
  rw [rounding,Batch.gaussian_eq,weights_loaded.2]
  exact Batch.apply_map _ _

/-- The fatal table case never enters either retry queue. Every probe
returns a well-formed accept or reject code, also on rejected tapes. -/
theorem valid (ha : Source.Admitted calendarProfile I.T 21000)
    (x : Seeds calendarProfile) (i : Coordinate calendar) :
    (Lookup.probe (seedParams weightWords) l j).isSome ∧
    (Lookup.probe (roundParams calendarProfile weightWords
      (flatCenters 14 calendarBytes I calendarProfile x i)) l j).isSome := by
  have c := calendar_checked_words I ha
  rw [c.equality]
  exact ⟨Checked.no_fault c.white l j,Checked.no_fault (c.round x i) l j⟩

/-- A false active bit masks every later result for the same column. -/
def prepare :=
  (seeds l j).bind fun x =>
    (rounding l (j+Job.seedCount*384) I x).map PreimageSampling.pack

theorem prepare_eq : prepare l j I = Job.perturb l j I := by
  simp only [prepare,Job.perturb,seeds_eq,rounding_eq]

def finish (y : Column calendar) :=
  (Twin.gpuDigits l (syndrome I y) (j+Job.firstPart*384)).map fun d => y + stack I.T d

def column := (prepare l j I).bind (finish l j I)

theorem column_eq (h : j+B ≤ l.length) : column l j I = Job.column l j I := by
  have ht : j+Job.firstPart*384+calendar.n*calendar.tau*384 ≤ l.length := by
    have hu := Job.size
    rw [Job.total,Nat.add_mul] at hu
    rw [Nat.add_assoc,hu]
    exact h
  rw [column,prepare_eq,Job.column]
  refine congrArg (Option.bind _) (funext fun y => ?_)
  simp only [finish,Twin.gpu_eq l _ _ ht,Option.map_map,Function.comp_def]

#print axioms seed_support
#print axioms valid
#print axioms column_eq
end Queued

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
