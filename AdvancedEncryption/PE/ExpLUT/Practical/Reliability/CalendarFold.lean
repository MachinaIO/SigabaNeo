import PE.ExpLUT.Practical.Reliability.CalendarLaneState

/-! Joint publication, with exact propagation of a single exhausted two-draw lane. -/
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
set_option maxRecDepth 2300

/-- Execute a list of complete pairs and publish the two results
at their original coefficient. -/
def fold (q : Lane → Option Z) : List Lane → Draws calendar → Option (Draws calendar)
  | [],D => some D
  | i::xs,D => (q i).bind fun w => fold q xs (put D i w)

theorem missing {q : Lane → Option Z} {i : Lane} {xs : List Lane}
    (h : q i = none) (hi : i ∈ xs) (D : Draws calendar) :
    fold q xs D = none := by
  induction xs generalizing D with
  | nil => cases hi
  | cons j xs ih =>
    rw [fold]
    rcases List.mem_cons.mp hi with rfl|hi
    · rw [h]; rfl
    · cases q j with
      | none => rfl
      | some w => exact ih hi _

theorem found {q : Lane → Option Z} {u : Lane → Z}
    (h : ∀ i, q i = some (u i)) (xs : List Lane) (D : Draws calendar)
    (hd : Gadget.Canonical D) :
    ∃ D', fold q xs D = some D' ∧ Gadget.Canonical D' ∧
      ∀ k, get D' k = if k ∈ xs then u k else get D k := by
  induction xs generalizing D with
  | nil => exact ⟨D,rfl,hd,fun k => by simp⟩
  | cons i xs ih =>
    obtain ⟨D',he,hc,hg⟩ := ih (put D i (u i)) (canonical D hd _ _)
    refine ⟨D',?_,hc,?_⟩
    · rw [fold,h,Option.bind_some,he]
    intro k
    rw [hg,get_put]
    by_cases eq : k = i
    · subst k; simp
    · simp [eq]

theorem assembled (q : Lane → Option Z) :
    fold q order ⟨0,0⟩ = (gather q).map realize := by
  by_cases h : ∀ i, (q i).isSome
  · let u := fun i => (q i).get (h i)
    have hu (i) : q i = some (u i) := (Option.some_get (h i)).symm
    obtain ⟨D,he,hc,hg⟩ := found hu order ⟨0,0⟩ (fun _ _ _ _ => rfl)
    have e : get D = u := funext fun i => (hg i).trans (ite_eq_left (cover i))
    rw [he,gather,dite_eq_left h,Option.map_some]
    exact congrArg some ((realization D hc).symm.trans (congrArg realize e))
  · rw [gather,dite_eq_right h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    have hq : q i = none := by
      cases he : q i with
      | none => rfl
      | some a => simp [he] at hi
    exact missing hq (cover i) _

#print axioms assembled
end Twin

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
