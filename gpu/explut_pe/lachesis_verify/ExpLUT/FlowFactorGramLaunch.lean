import ExpLUT.FlowFactorGram

/-! Setup of the Gram loops, including both signed widening conversions. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

/-- Registers preserved during conversion of the slot's rectangular trapdoor. -/
structure TopVars (f : Factor) (x : File) : Prop where
  threads : x 0 = 32
  group : x 1 = 0
  lane : x 2 = f.slot
  localBase : x 6 = stack
  handle : x 7 = f.base
  offset : x 13 = f.slot * frect f.wide

macro "fctop " h:term:max : tactic => `(tactic|
  (constructor
   · simpa [put] using TopVars.threads $h
   · simpa [put] using TopVars.group $h
   · simpa [put] using TopVars.lane $h
   · simpa [put] using TopVars.localBase $h
   · simpa [put] using TopVars.handle $h
   · simpa [put] using TopVars.offset $h))

theorem factor_gram_launch (f : Factor) (x : File) (w fuel : Nat)
    (h : TopVars f x) (hb : 2300000000 ≤ fuel) :
    f.cost 377 x w fuel := by
  have h0 := h.threads
  have h1 := h.group
  have h2 := h.lane
  have h13 := h.offset
  have rows := f.maximum
  have positive := f.minimum
  have hslot := f.active
  have hq := f.group_bound
  have ht := f.traps_bound
  unfold Factor.cost
  fcput f.slot
  · fcindex
  fcput 32
  · fcindex
  fcput 0
  · fcindex
  fcput f.slot
  · fcindex
  fcput (f.slot * frect f.wide)
  · simp [value,put,h13,AluOp.apply,ofInt,toInt]; split_ifs <;> omega
  fcput (f.slot * fsquare f.wide)
  · fcindex
  fcput (f.slot * fsquare f.wide)
  · finfer
  fcput 0
  · rfl
  fcput 0
  · rfl
  refine factor_gram f _ w 0 (frows f.wide-1) _ ?_ ?_ (by omega) (by fcbudget)
  · constructor
    · exact ⟨by simp [put,h0],by simp [put,h1],by simp [put,h2],by simp [put,h.handle],by simp [put]⟩
    · simp [put]
    · simp [put]
  · simp [put]

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_gram_launch
end ExpLUT
