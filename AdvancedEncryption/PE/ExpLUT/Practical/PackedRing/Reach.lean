import PE.ExpLUT.Practical.PackedRing.Trace

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
open PreimageSampling BlockSampler FastWords Cslib.Probability

theorem places_two (j : Place calendar) : j = zeroPlace ∨ j = onePlace := by
  have h : j.val < 2 := j.isLt
  have hz : zeroPlace.val = 0 := rfl
  have hu : onePlace.val = 1 := rfl
  rcases (show j.val = 0 ∨ j.val = 1 by omega) with he|he <;>
    [left;right] <;> apply Fin.ext <;> omega

theorem reached {v : Compact.R calendar} {S : Draws calendar}
    (hs : some S ∈ (gSteps actual v (GPV.schedule calendar) ⟨0,0⟩).support) :
    Reached v S := by
  obtain ⟨hc,hh⟩ := trace_all hs
  intro i r
  obtain ⟨D₀,_,ht,_,_⟩ := hh (i,r,zeroPlace)
  obtain ⟨D,hc',ha,hu,hl⟩ := hh (i,r,onePlace)
  have he : S.t i r = D.t i r := hl (i,r,zeroPlace) ((Gadget.lane_lt ..).mpr (by decide))
  have hv : D.a i onePlace r = 0 := hu (i,r,onePlace) le_rfl
  have hz : Start D i r := by
    intro j
    rcases places_two j with e|e <;> rw [e]
    · exact hc' _ _ _ rfl
    · exact hv
  have hw : GPV.write (i,r,zeroPlace) D (S.t i r) = D := by
    rw [he]
    simp [GPV.write]
  refine ⟨D,S.t i r,S.a i onePlace r,hz,?_,?_,?_⟩
  · exact ht
  · rw [hw];exact ha
  intro j
  rw [putLift,hw]
  let C := GPV.write (i,r,onePlace) D (S.a i onePlace r)
  have ht' : S.t i r = C.t i r := he
  have hd (j : Place calendar) : S.a i j r = C.a i j r := by
    rcases places_two j with e|e <;> rw [e]
    · exact (hc _ _ _ rfl).trans (Gadget.write_canonical (i,r,onePlace) D hc' _ _ _ _ rfl).symm
    · exact (same_digit (by decide : onePlace.val ≠ 0)).symm
  change finishDigit v S i j r = finishDigit v C i j r
  simp only [finishDigit,liftValue,hd,ht']

theorem tape_reached {v : Compact.R calendar} {S : Draws calendar}
    {tape : List Bool}
    (hs : (FiniteSampler.steps actual v (GPV.schedule calendar) ⟨0,0⟩).read tape = some S) :
    Reached v S :=
  reached (hs ▸ tape_steps actual v (GPV.schedule calendar) ⟨0,0⟩ tape)

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
