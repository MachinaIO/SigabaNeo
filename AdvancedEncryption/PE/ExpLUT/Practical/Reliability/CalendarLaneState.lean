import PE.ExpLUT.Practical.Reliability.CalendarLaneOrder
import PE.ExpLUT.Practical.FastWordChecks

/-! The center and the digit update in a two-draw lane depend only on local state. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Twin
open Compact GPV
set_option maxRecDepth 2300

def put (D : Draws calendar) (i : Lane) (w : Z) :=
  write (hi i) (write (lo i) D w.1) w.2

def get (D : Draws calendar) (i : Lane) : Z :=
  (D.t i.1 i.2,D.a i.1 (hi i).2.2 i.2)

def realize (u : Lane → Z) : Draws calendar where
  t i k := (u (i,k)).1
  a i j k := if j.val = 0 then 0 else (u (i,k)).2

theorem get_put (D : Draws calendar) (i k : Lane) (w : Z) :
    get (put D i w) k = if k = i then w else get D k := by
  obtain ⟨i,r⟩ := i
  obtain ⟨k,t⟩ := k
  by_cases h : k = i
  · subst k
    by_cases e : t = r
    · subst t; simp [get,put,lo,hi,write]
    · simp [get,put,lo,hi,write,e]
  · simp [get,put,lo,hi,write,h]

theorem canonical (D : Draws calendar) (hd : Gadget.Canonical D) (i : Lane) (w : Z) :
    Gadget.Canonical (put D i w) :=
  Gadget.write_canonical _ _ (Gadget.write_canonical _ _ hd _) _

theorem realization (D : Draws calendar) (hd : Gadget.Canonical D) : realize (get D) = D := by
  obtain ⟨t,a⟩ := D
  simp only [realize,get,hi,Draws.mk.injEq,true_and]
  funext i j r
  split
  · rename_i h
    exact (hd i j r h).symm
  · rename_i h
    have hj : j.val < 2 := j.isLt
    have he : j = (⟨1,by decide⟩ : Place calendar) := Fin.ext (by change j.val=1;omega)
    subst j
    rfl

theorem fresh {D : Draws calendar} {i k : Lane} (h : k ≠ i) (w : Z)
    (hs : FastWords.Start D k.1 k.2) : FastWords.Start (put D i w) k.1 k.2 := by
  obtain ⟨i,r⟩ := i
  obtain ⟨k,t⟩ := k
  intro b
  by_cases e : k = i
  · subst k
    have et : t ≠ r := fun g => h (by rw [g])
    by_cases eb : b = (⟨1,by decide⟩ : Place calendar)
    · subst b; simp [put,lo,hi,write,et,hs _]
    · simp [put,lo,hi,write,eb,hs _]
  · simp [put,lo,hi,write,e,hs _]

theorem low (v : R calendar) (D : Draws calendar) (i : Lane) :
    Job.parameters v (lo i) D = Job.parameters v (lo i) ⟨0,0⟩ := by
  simp only [Job.parameters,digitParams,lo,center,↓reduceIte]

theorem high (v : R calendar) (D : Draws calendar) (i : Lane) (x : ℤ)
    (h : FastWords.Start D i.1 i.2) :
    Job.parameters v (hi i) (write (lo i) D x) =
      Job.parameters v (hi i) (write (lo i) ⟨0,0⟩ x) := by
  simp [Job.parameters,digitParams,hi,lo,center,liftValue,write,h _]

#print axioms get_put
#print axioms high
end Twin

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
