import PE.ExpLUT.Practical.Reliability.CalendarPerturb
import PE.ExpLUT.Practical.Reliability.FastProfiles
import PE.ExpLUT.Practical.Reliability.CalendarExtension

/-! The calendar anchor column and its independent retries from indexed words at every row address. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Job
set_option maxRecDepth 2000
open SpectralSampler Compact FastTransform

theorem split_draw (P : Profile p) (hi : Initialized P factors)
    (I : Input p) (d : ℕ) (l : List Packet) (j : ℕ) :
    let a := p.mB*p.n+p.mB*p.n
    let tab := generated P factors hi
    (rawColumn d I P tab).read (Window.bits l j (a+p.n*p.tau)) =
     ((FiniteSampler.perturb tab (rawScheme d I P)).read (Window.bits l j a)).bind fun y =>
       let v := syndrome I y
       ((FiniteSampler.steps tab v (GPV.schedule p) ⟨0,0⟩).read
         (Window.bits l (j+a*384) (p.n*p.tau))).map fun z =>
           y + stack I.T (finish P.ok v z) := by
  dsimp only [rawColumn,FiniteSampler.Draw.attempt,FiniteSampler.Draw.thenRead,
    FiniteSampler.Draw.map,Function.comp_apply]
  rw [size_perturb P hi I d,Window.take,Window.drop]

local instance : NeZero calendar.q := ⟨calendar_fits.hq.ne'⟩

abbrev total := firstPart+calendar.n*calendar.tau

theorem size : total*384 = B := by
  rfl

def column (l : List Packet) (j : ℕ) (I : Input calendar) : Option (Column calendar) :=
  (perturb l j I).bind fun y =>
    let v := syndrome I y
    (steps l v (GPV.schedule calendar) ⟨0,0⟩ (j+firstPart*384)).map fun z =>
      y + stack I.T (finish calendarProfile.ok v z)

theorem column_eq (l : List Packet) (j : ℕ) (h : j+B ≤ l.length)
    (I : Input calendar) (ha : Source.Admitted calendarProfile I.T 21000) :
    column l j I =
      (rawColumn 14 I calendarProfile tabs).read (slot (tape l) (j*64) (columnBits calendar)) := by
  have ht : j+firstPart*384+calendar.n*calendar.tau*384 ≤ l.length := by
    have he := size
    rw [total,Nat.add_mul] at he
    exact (Nat.add_assoc j _ _).le.trans ((congrArg (j+·) he).le.trans h)
  have hp : j+firstPart*384 ≤ l.length := (Nat.le_add_right _ _).trans ht
  have hb : columnBits calendar = total * db := by
    rw [col_size,Window.width,←Nat.mul_assoc, size]
  rw [column,perturb_eq l j hp I ha,hb,← Window.bits,total,tabs,firstPart,seedCount]
  rw [split_draw calendarProfile calendarInitialized I 14 l j]
  refine congrArg (Option.bind ((FiniteSampler.perturb (generated calendarProfile factors calendarInitialized)
    (rawScheme 14 I calendarProfile)).read (Window.bits l j
      (calendar.mB*calendar.n+calendar.mB*calendar.n)))) ?_
  funext y
  have hd := complete l (syndrome I y) (j+firstPart*384) ht
  rw [tabs,firstPart,seedCount] at hd
  dsimp only
  rw [hd]

def row (r : ℕ) (l : List Packet) (I : Input calendar) (i : Fin calendar.W) :=
  Extension.first r fun t => ColumnRetry.check (column l (columnBase r i t) I)

theorem row_eq (r : ℕ) (l : List Packet) (hl : keyWords r ≤ l.length)
    (I : Input calendar) (ha : Source.Admitted calendarProfile I.T 21000) (i : Fin calendar.W) :
    row r l I i = Extension.first r fun t => ColumnRetry.check
      ((rawColumn 14 I calendarProfile tabs).read (List.ofFn
        (Extension.slice (tape l) (ColumnRetry.start calendar r i t) (columnBits calendar)))) := by
  unfold row
  refine congrArg (Extension.first r) ?_
  funext t
  have h := (inside i t ⟨B-1,by decide⟩).2
  have hi : columnBase r i t + B ≤ l.length := by
    change columnBase r i.val t.val + (B-1) < columnEnd r at h
    unfold keyWords at hl
    unfold B at *
    omega
  rw [at_column,Extension.slice_list _ _ _ (by rw [col_size,tape_size];omega),
    column_eq l _ hi I ha]

#print axioms column_eq
#print axioms row_eq
end Job

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
