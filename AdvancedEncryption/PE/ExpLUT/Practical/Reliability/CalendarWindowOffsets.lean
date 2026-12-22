import PE.ExpLUT.Practical.Reliability.CalendarKeyWords

/-! Reordering terminal draws and streaming helpers leave every word address fixed for a common invocation. -/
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
set_option maxRecDepth 2600

/-- The final four candidate reservations shift the start, keeping
the within-candidate polynomial and coefficient offsets identical. -/
def wordBase (r c : ℕ) (j : Col) (k : Fin calendar.n) :=
  candidateStart c r + ((j.val-75520)*32768+k.val)*384

theorem launch_position (r c : ℕ) (j : Col) (h : ¬ j.val < calendar.W*calendar.mB)
    (k : Fin calendar.n) :
    Cursor.position r (Extension.indexOf calendar j h k) c = wordBase r c j k := by
  rw [Cursor.position,Extension.index_val]
  rfl

variable (r c : ℕ) (i : Wave) (k : Fin calendar.n)

theorem helper_position (a : Rank) (j : Lane) :
    wordBase r c (posH i a j) k =
      candidateStart c r + ((i.val*45+rankOf (exponent a))*60+j.val)*noise+k.val*384 := by
  rw [wordBase,rank_eq]
  dsimp only [posH,noise,gaussianWords]
  omega

theorem dc_position (j : Half) :
    wordBase r c (posD i j) k =
      candidateStart c r + dcStart + (i.val*30+j.val)*noise+k.val*384 := by
  dsimp only [wordBase,posD,dcStart,noise,gaussianWords]
  omega

theorem identity_position :
    wordBase r c (posI i) k = candidateStart c r + identity + i.val*noise+k.val*384 := by
  dsimp only [wordBase,posI,identity,dcStart,noise,gaussianWords]
  omega

theorem output_position (j : Lane) :
    wordBase r c (posO j) k = candidateStart c r + output + j.val*noise+k.val*384 := by
  dsimp only [wordBase,posO,output,identity,dcStart,noise,gaussianWords]
  omega

#print axioms launch_position
#print axioms helper_position
#print axioms output_position
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
