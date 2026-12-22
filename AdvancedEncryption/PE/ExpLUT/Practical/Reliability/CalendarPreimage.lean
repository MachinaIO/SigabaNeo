import PE.ExpLUT.Practical.Reliability.CalendarResidual
import PE.ExpLUT.Practical.Reliability.CalendarAnchorCheck

/-! Packed preimage from the master, indexed packets and transformed target. The ring input occurs only in the proof. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Block
open PackedRing
set_option maxRecDepth 3100

variable (l : List Packet) (j : ℕ) (K : PK calendar) (T : Trap calendar) (Y : Memory)

/-- No ring target or coefficient reference is used to prepare the active mask. -/
def prepare := Signed.perturb l j (⟨0,T,0⟩ : Input calendar)

def both {α : Type} (f g : α → Bool) (z : α) : Option α :=
  if f z then if g z then some z else none else none

theorem both_spec {α : Type} {f g : α → Bool} {z y : α} (h : both f g z = some y) :
    f y = true ∧ g y = true := by
  unfold both at h
  split at h
  · split at h
    · cases Option.some.inj h
      exact ⟨by assumption,by assumption⟩
    · contradiction
  · contradiction

theorem both_pass {α : Type} (f g : α → Bool) (z : α) (hf : f z = true) (hg : g z = true) :
    both f g z = some z := by simp [both,hf,hg]

theorem both_fail {α : Type} (f g : α → Bool) (z : α) (hf : f z ≠ true) :
    both f g z = none := by simp [both,hf]

def screen := both cutoff (fun y => empty (equation K Y y))

/-- Inverse readback, gadget samples, signed convolution, cutoff, and
the device equation in that order. Keep the signed buffer for later use. -/
def finish (x : AnchorInt) : Option AnchorInt :=
  let v := download false (residual K Y x)
  (Signed.anchor l j (⟨0,T,0⟩ : Input calendar) x v).bind (screen K Y)

def candidate := (prepare l j T).bind (finish l j K T Y)

theorem safe_store {x : AnchorInt} (h : cutoff x = true) (i : Coordinate calendar) :
    |x i| ≤ 2610114297 := by
  rw [cutoff,within_eq] at h
  obtain ⟨u,i⟩ := i
  cases u with
  | inl r =>
    have he := h (Fin.castAdd calendar.tau r) i
    simp only [signedRow,Fin.addCases_left] at he
    exact abs_le.mpr he
  | inr r =>
    have he := h (Fin.natAdd calendar.mBar r) i
    simp only [signedRow,Fin.addCases_right] at he
    exact abs_le.mpr he

theorem kept {y : AnchorInt} (h : candidate l j K T Y = some y) :
    cutoff y = true ∧ empty (equation K Y y) = true := by
  obtain ⟨x,_,hx⟩ := Option.bind_eq_some_iff.mp h
  unfold finish at hx
  rw [Option.bind_eq_some_iff] at hx
  obtain ⟨z,_,hz⟩ := hx
  exact both_spec (f := cutoff) (g := fun a => empty (equation K Y a)) (z := z) hz

theorem screen_eq {y : AnchorInt} (hb : ∀ i, |y i| < 2^63) (hw : empty (equation K Y y) = true) :
    (screen K Y y).map encodeAnchor = ColumnRetry.check (some (encodeAnchor y)) := by
  unfold screen
  by_cases hc : cutoff y = true
  · rw [both_pass cutoff (fun a => empty (equation K Y a)) y hc hw,Option.map_some]
    exact (ColumnRetry.check_some.mpr ⟨rfl,(cutoff_iff hb).mp hc⟩).symm
  · rw [both_fail cutoff (fun a => empty (equation K Y a)) y hc,Option.map_none]
    symm
    apply (ColumnRetry.check_none _).mpr
    rintro ⟨z,hz,hb'⟩
    cases Option.some.inj hz
    exact hc ((cutoff_iff hb).mpr hb')

variable (I : Input calendar) {w : List Bool}
    (hm : master factors w = some I.T) (ha : Source.Admitted calendarProfile I.T 21000)
    (hl : j+B ≤ l.length) (hp : Matches K I) (hy : Spec Y I.u)
include hm ha hl hp hy

theorem finish_eq {x : AnchorInt} (hx : prepare l j I.T = some x) :
    (finish l j K I.T Y x).map encodeAnchor =
      ColumnRetry.check (Queued.finish l j I (encodeAnchor x)) := by
  have hh : Signed.perturb l j I = some x := hx
  obtain ⟨s,hs⟩ := Signed.range l j I hl ha hh
  have hr : ∀ i, |x i| < 2^63 := fun i =>
    (round_bounds ha hs i).trans (by decide)
  unfold finish
  change (Option.bind (Signed.anchor l j I x (download false (residual K Y x))) (screen K Y)).map encodeAnchor = _
  rw [residual_eq K I Y hp hy hr,← Signed.anchor_eq l j I hm hl x]
  cases hv : Signed.anchor l j I x (syndrome I (encodeAnchor x)) with
  | none =>
    rw [Option.bind_none,Option.map_none]
    exact ((ColumnRetry.check_none none).mpr (by simp [Extension.badColumn])).symm
  | some y =>
    have hb := (Signed.safety l j I hm ha hl hh _ hv).2
    have hw := (checked_iff K I Y hp hy hb).mpr (Signed.equation l j I hm hl hv)
    rw [Option.bind_some,Option.map_some]
    exact screen_eq K Y hb hw

theorem candidate_eq :
    (candidate l j K I.T Y).map encodeAnchor = ColumnRetry.check (Job.column l j I) := by
  rw [← Queued.column_eq l j I hl,Queued.column,← Signed.perturb_eq]
  change (Option.bind (prepare l j I.T) _).map _ =
    ColumnRetry.check (((prepare l j I.T).map encodeAnchor).bind _)
  cases hx : prepare l j I.T with
  | none =>
    rw [Option.bind_none,Option.map_none,Option.bind_none]
    exact ((ColumnRetry.check_none none).mpr (by simp [Extension.badColumn])).symm
  | some x =>
    rw [Option.bind_some,Option.map_some,Option.bind_some]
    exact finish_eq l j K Y I hm ha hl hp hy hx

#print axioms candidate_eq
#print axioms kept
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
