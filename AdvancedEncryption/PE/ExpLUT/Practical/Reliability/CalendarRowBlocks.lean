import PE.ExpLUT.Practical.Reliability.CalendarRedraw

/-! Thirty-two batches of eight anchor rows, complete extension reservations and the indexed KeyGen law. -/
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
open SpectralSampler
set_option maxRecDepth 2500

local instance : NeZero calendar.q := ⟨calendar_fits.hq.ne'⟩

def rank : Fin calendar.W ≃ Fin 32 × Fin 8 := (finProdFinEquiv (m := 32) (n := 8)).symm

theorem rank_address (a : Fin 32) (k : Fin 8) : (rank.symm (a,k)).val = 8*a.val+k.val := by
  change k.val+8*a.val = _
  omega

variable (r : ℕ) (l : List Packet) (F : FinitePE.BP calendar)
    (K : PK calendar) (T : Trap calendar) (v : Key calendar)

def block (a : Fin 32) :=
  let y := fun k => initial r l (target K T F v (rank.symm (a,k))) (rank.symm (a,k))
  gather fun k =>
    let i := rank.symm (a,k)
    redraw r l (target K T F v i) i (y k)

def anchors :=
  (gather (fun a => block r l F K T v a)).map fun y i => y (rank i).1 (rank i).2

theorem anchors_eq (hl : keyWords r ≤ l.length) :
    anchors r l F K T v = Job.anchors r l F K T v := by
  rw [anchors,Job.anchors]
  simp only [block,row_eq r l _ _ hl]
  apply Option.ext
  intro x
  rw [Option.map_eq_some_iff,Batch.gathered]
  constructor
  · rintro ⟨y,h,rfl⟩ i
    have he := GeneratedKey.gather_at _ (GeneratedKey.gather_at _ h (rank i).1) (rank i).2
    simp only [Prod.mk.eta,Equiv.symm_apply_apply] at he
    exact he
  · intro h
    exact ⟨fun a k => x (rank.symm (a,k)),Batch.gathered.mpr fun a =>
      Batch.gathered.mpr fun k => h _,funext fun i => congrArg x (rank.symm_apply_apply i)⟩

def issue : Option (Key calendar) :=
  (Batch.extensions r l).bind fun u =>
    let base := Extension.inflate calendar u
    (anchors r l F K T base).bind (checkedKey base)

theorem issue_eq (hl : keyWords r ≤ l.length) :
    issue r l F K T = Job.issue r l F K T := by
  simp only [issue,Job.issue,Batch.extensions_eq,anchors_eq r l F K T _ hl]

theorem exact_key (hl : keyWords r ≤ l.length) (ha : Source.Admitted calendarProfile T 21000) :
    issue r l F K T = (RadixTwo.calendarBody r).run F K T (tape l) :=
  (issue_eq r l F K T hl).trans (Job.issue_eq r l F K T hl ha)

#print axioms rank_address
#print axioms exact_key
end Queued

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
