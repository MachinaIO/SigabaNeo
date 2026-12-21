import PE.ExpLUT.Practical.Reliability.CalendarGuard
import PE.ExpLUT.Practical.PackedRingChecks

/-! Preserve the signed output of the active rounding queue through its first packed encoding. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Signed
open SpectralSampler FastTransform FastWords PackedRing IntegerTable
set_option maxRecDepth 2600

theorem gather_map {ι α β : Type} [Fintype ι] (f : ι → Option α) (g : ι → α → β) :
    (gather f).map (fun v i => g i (v i)) =
      gather (fun i => (f i).map (g i)) := by
  cases h : gather f with
  | some v =>
    symm
    exact Batch.gathered.mpr fun i => by rw [GeneratedKey.gather_at _ h i];rfl
  | none =>
    symm
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro v hv
    have he : ∀ i, (f i).isSome := fun i => by
      obtain ⟨x,hx,_⟩ := Option.map_eq_some_iff.mp (GeneratedKey.gather_at _ hv i)
      rw [hx];rfl
    have ht := (Preflight.all f).mpr he
    rw [h] at ht
    cases ht

variable (l : List Packet) (j : ℕ) (I : Input calendar) (s : Seeds calendarProfile)
abbrev Idx := Coordinate calendar

def atRound (i : Idx) := j+(FiniteSampler.coordinateOrder calendar i).val*384
def packets (i : Idx) := Window.bits l (atRound j i) 1

def rounding : Option AnchorInt :=
  Batch.gaussian (FiniteSampler.coordinateOrder calendar)
    (fun i => roundParams calendarProfile weightWords
      (flatCenters 14 calendarBytes I calendarProfile s i)) l (atRound j) some

def read (i : Idx) :=
  Lookup.read (roundParams calendarProfile factors
    (flatCenters 14 calendarBytes I calendarProfile s i)) l (atRound j i) 128

theorem read_eq : rounding l j I s = gather (read l j I s) := by
  have h (x : Option ℤ) : x.bind some = x := by cases x <;> rfl
  rw [rounding,Batch.gaussian_eq,weights_loaded.2]
  simp only [h]
  rfl

theorem encoded :
    (rounding l j I s).map encodeAnchor =
      (Queued.rounding l j I s).map PreimageSampling.pack := by
  rw [Queued.rounding_eq,Job.flatRounding,read_eq]
  have he := gather_map (read l j I s) (fun _ z => (z : ZMod calendar.q))
  exact (Option.map_map PreimageSampling.pack (fun f : AnchorInt => fun i => (f i : ZMod calendar.q))
    (gather (read l j I s))).symm.trans
    (congrArg (Option.map PreimageSampling.pack) he)

theorem inside (h : j+Job.seedCount*384 ≤ l.length) (i : Idx) :
    atRound j i+384 ≤ l.length := by
  have hi := (FiniteSampler.coordinateOrder calendar i).isLt
  simp only [Coordinate,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] at hi
  unfold atRound
  have hx : (FiniteSampler.coordinateOrder calendar i).val < Job.seedCount := hi
  omega

theorem rounded (ha : Source.Admitted calendarProfile I.T 21000)
    (h : j+Job.seedCount*384 ≤ l.length) {x : AnchorInt} (hx : rounding l j I s = some x) :
    Rounded I s x (packets l j) := by
  intro i
  have hi := Shape.calendar_rounding I ha s i
  rw [← calendar_centers I ha] at hi
  rw [read_eq] at hx
  have ht := GeneratedKey.gather_at _ hx i
  rw [read,Window.scalar _ hi (calendarInitialized.rounding _) _ _ (inside l j h i)] at ht
  exact ht

def perturb := (Queued.seeds l j).bind fun z =>
  rounding l (j+Job.seedCount*384) I z

theorem perturb_eq : (perturb l j I).map encodeAnchor = Queued.prepare l j I := by
  rw [perturb,Queued.prepare]
  cases Queued.seeds l j with
  | none => rfl
  | some x =>
    rw [Option.bind_some,Option.bind_some]
    exact encoded l (j+Job.seedCount*384) I x

#print axioms rounded
#print axioms perturb_eq
end Signed

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
