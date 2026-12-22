import PE.ExpLUT.Practical.Reliability.CalendarAccumulate

/-! Setup accumulates the trapdoor product in 265 launches and subtracts it from the gadget weights in the final 30 columns. -/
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

variable (a : Left calendar) (T : Trap calendar)

def rightStep (z : Memory) (j : Fin calendar.mBar) :=
  encrypt false false z (shift false j (slots false a)) (signedBatch false (trapInt T j))

def rightAccum := (List.finRange calendar.mBar).foldl (rightStep a T) clear

theorem right_eq {w : List Bool} (hm : master factors w = some T) (i : Fin calendar.tau) :
    Given false (rightAccum a T) i (∑ j, negacyclicMul (a j) (T j i)) := by
  let P := fun Z (v : Compact.R calendar) => Given false Z i v
  have step (z : Memory) (x : Compact.R calendar) (h : P z x) (j : Fin calendar.mBar) :
      P (rightStep a T z j) (x + negacyclicMul (a j) (T j i)) := by
    have hu : Given false (slots false a) j (a j) := slots_eq false a j
    have ht : Given false (signedBatch false (trapInt T j)) i (T j i) := by
      have hp := signedBatch_eq false (trapInt T j) i (fun r =>
        (master_bound hm j i r).trans_lt (by decide))
      have hc : (fun r => (trapInt T j i r : ZMod (modulus false))) = T j i := by
        funext r
        exact ZMod.coe_valMinAbs _
      rw [hc] at hp
      exact hp
    have hz : Given false z i x := h
    have e := encrypt_eq (big := false) (Z := z) (v := x) (x := a j) (y := T j i)
      (p := i) false hz (shift_eq hu) ht
    rw [ite_eq_right (by decide : ¬false = true)] at e
    exact e
  have hg := sequential P (rightStep a T) (fun j => negacyclicMul (a j) (T j i))
    step clear 0 (show P clear 0 from spectrum_zero false)
  rw [zero_add] at hg
  exact hg

def source (j : Fin calendar.mB) : Buffer :=
  if j.val < calendar.mBar then PackedRing.read false (slots false a) j.val
  else PackedRing.sub (weightSlots (j.val-calendar.mBar))
    (PackedRing.read false (rightAccum a T) (j.val-calendar.mBar))

def desired : Fin calendar.mB → Compact.R calendar :=
  Fin.addCases a (right (p := calendar) ⟨a,T,0⟩)

theorem source_eq {w : List Bool} (hm : master factors w = some T) (j : Fin calendar.mB) :
    Spectrum false (source a T j) (desired a T j) := by
  refine Fin.addCases (motive := fun j : Fin (calendar.mBar+calendar.tau) =>
    Spectrum false (source a T j) (desired a T j)) ?_ ?_ j
  · intro i
    simp only [source,Fin.val_castAdd,ite_eq_left i.isLt,desired,Fin.addCases_left]
    exact slots_eq false a i
  · intro i
    have he : ¬ calendar.mBar+i.val < calendar.mBar := by omega
    simp only [source,Fin.val_natAdd,ite_eq_right he,Nat.add_sub_cancel_left,desired,Fin.addCases_right]
    have h := Spectrum.sub (weight_spectrum (d := i.val) i.isLt) (right_eq a T hm i)
    have hw : Compact.mono (n := calendar.n) 0 (crtWeight calendar i : ZMod calendar.q) =
        (fun k => if k.val = 0 then (crtWeight calendar i : ZMod calendar.q) else 0) := by
      funext k
      rfl
    rw [right,← hw]
    exact h

#print axioms right_eq
#print axioms source_eq
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
