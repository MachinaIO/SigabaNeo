import PE.ExpLUT.Practical.Reliability.CalendarFixtureFlags

/-! The aggregate abort status and disjoint successful publications recover the exact gathered row on synchronization. -/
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

def publish (f : ι → Option α) (mem : ι → α) (i : ι) :=
  match f i with
  | some x => Function.update mem i x
  | none => mem

omit [Fintype ι] in
theorem written (f : ι → Option α) (xs : List ι) (mem : ι → α) (i : ι)
    {v : α} (h : f i = some v) :
    xs.foldl (publish f) mem i = if i ∈ xs then v else mem i := by
  induction xs generalizing mem with
  | nil => simp
  | cons j xs ih =>
    rw [List.foldl_cons,ih]
    by_cases he : i=j
    · subst j
      rw [publish,h]
      simp
    · unfold publish
      cases f j <;> simp [he]

/-- Linearized atomic updates and disjoint payload writes may be observed
in different orders. There is one synchronization before publication. -/
def output (cut : ι → Bool) (f : ι → Option α)
    (flags values : List ι) (mem : ι → α) :=
  if combine (reason cut f) flags = 0 then some (values.foldl (publish f) mem) else none

theorem finished (cut : ι → Bool) (f : ι → Option α)
    (flags values : List ι) (mem : ι → α)
    (hf : ∀ i, i ∈ flags) (hv : ∀ i, i ∈ values) :
    output cut f flags values mem = gather f := by
  rw [output]
  split
  · rename_i h
    symm
    apply Batch.gathered.mpr
    intro i
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ((pending cut f hf).mp h i)
    rw [written _ _ _ _ hx,ite_eq_left (hv i),hx]
  · rename_i hn
    have h := mt (fun hs => (pending cut f hf).mpr ((Preflight.all f).mp hs)) hn
    cases he : gather f with
    | none => rfl
    | some _ => rw [he] at h;exact (h rfl).elim

#print axioms written
#print axioms finished
end Flags

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
