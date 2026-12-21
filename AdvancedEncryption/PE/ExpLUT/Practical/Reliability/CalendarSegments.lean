import PE.ExpLUT.Practical.Reliability.CalendarReservations
import PE.ExpLUT.Practical.Reliability.CalendarWindowOffsets

/-! Recover each extension address of the 640-step cursor from its launch base, local coefficient, candidate and within-candidate trial. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Bus
open Call
set_option maxRecDepth 2600
namespace Region

def extensionGuard (base jobs : ℕ) :=
  base%384 = 0 ∧ base < E ∧ 0 < jobs ∧ jobs ≤ (E-base)/384

theorem guard_poly {j count : ℕ} (hc : 0 < count) (hj : j+count ≤ 699196) :
    extensionGuard (j*noise) (count*32768) := by
  have hd : j*noise%384 = 0 := by
    rw [noise,gaussianWords,← Nat.mul_assoc,Nat.mul_mod_left]
  have hl : j*noise < E := by unfold noise gaussianWords E;omega
  refine ⟨hd,hl,by omega,(extension_range hl).mpr ?_⟩
  unfold E noise gaussianWords
  omega

theorem extension_calls (row : Fin 256) (rank : Fin 45) :
    extensionGuard ((row.val*45+rank.val)*60*noise) (60*32768) ∧
    extensionGuard (dcStart+row.val*30*noise) (30*32768) ∧
    extensionGuard (identity+row.val*noise) 32768 ∧
    extensionGuard output (60*32768) := by
  refine ⟨guard_poly (by decide) (by omega),?_,?_,?_⟩
  · have he : dcStart+row.val*30*noise = (691200+row.val*30)*noise := by rw [Nat.add_mul];rfl
    rw [he]; exact guard_poly (by decide) (by omega)
  · have he : identity+row.val*noise = (698880+row.val)*noise := by rw [Nat.add_mul];rfl
    rw [he]; exact guard_poly (count:=1) (by decide) (by omega)
  · exact guard_poly (j:=699136) (count:=60) (by decide) (by decide)

def extensionSlice (r c base jobs : ℕ) := triple (candidateStart c r+base) jobs

theorem extension_safe (r : ℕ) (c : Fin 5) {base jobs : ℕ}
    (g : extensionGuard base jobs) :
    (extensionSlice r c base jobs).Fits (limit r .key) :=
  extensionFits r c ((extension_range g.2.1).mp g.2.2.2)

theorem slot_layout : Cursor.slotCount = 699196*32768 := by
  rw [Cursor.slotCount,Extension.slots,Extension.calendar_slots]
  rfl

theorem at_slot {j count : ℕ} (hj : j+count ≤ 699196)
    (i : Fin (count*32768)) : j*32768+i.val < Cursor.slotCount := by
  rw [slot_layout];omega

def slotAt {j count : ℕ} (h : j+count ≤ 699196) (i : Fin (count*32768)) :=
  (⟨j*32768+i.val,at_slot h i⟩ : Fin Cursor.slotCount)

theorem candidate_probe (r : ℕ) (l : List Packet) {j count : ℕ} (hj : j+count ≤ 699196)
    (i : Fin (count*32768)) (t : Fin 640) :
    (extensionSlice r (t.val/128) (j*noise) (count*32768)).run l Cursor.spec i 0 (t.val%128) =
    Cursor.fetch r l (slotAt hj i) t.val := by
  rw [extensionSlice,three_value,Cursor.fetch,Cursor.position,slotAt]
  rw [show candidateStart (t.val/128) r+j*noise+i.val*384 =
    candidateStart (t.val/128) r+(j*32768+i.val)*384 by unfold noise gaussianWords;ring]

#print axioms extension_calls
#print axioms candidate_probe
end Region
end Bus

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
