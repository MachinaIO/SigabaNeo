import PE.ExpLUT.Practical.Reliability.CalendarLaw

/-! End-to-end bounds from random bytes. Off-domain behavior is charged before inspecting a decryption. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Call
open Correctness SpectralSampler
local instance : NeZero calendar.q := ⟨calendar_fits.hq.ne'⟩

variable {r : ℕ} (F : FinitePE.BP calendar) (x : Attr calendar) (b : Bool)

theorem no_key (H : Fits p) (G : FinitePE.BP p) {A : Option (PK p × Trap p)}
    (key : PK p → Trap p → Option (Key p)) (cipher : PK p → Option (CT p))
    {K : PK p} {T : Trap p} (h : A = some (K,T)) (hk : key K T = none) :
    (reply H G A key cipher).2.2.2 = [] := by
  simp only [h,reply,hk,serialize]

/-- The rule is applied to the trapdoor before KeyGen.
The returned bit is empty when this check fails. -/
theorem excluded_abort (z : Buffers r) (hz : excluded z) :
    (emitted admissible F x b z).2.2.2 = [] := by
  obtain ⟨K,T,h,e⟩ := hz
  unfold emitted
  exact no_key calendar_fits F _ _ h (reject e)

/-- Charge the event that a call is outside the domain or fails. This is
one event. An unfiltered implementation may return anything off-domain. -/
theorem charge (hr : 23 ≤ r) (auth : F.result x = 0)
    (run : Buffers r → Core.Transcript)
    (agree : ∀ z, ¬excluded z → run z = emitted admissible F x b z) :
    chance (fairBuffers r) (fun z => excluded z ∨ (run z).2.2.2 ≠ [b]) ≤
      ENNReal.ofReal (4391/10^18) := by
  have ha := checked_failure F x b hr auth
  rw [replyLaw,chance_map] at ha
  refine le_trans (MeasureTheory.measure_mono ?_) ha
  intro z h
  change (emitted admissible F x b z).2.2.2 ≠ [b]
  by_cases e : excluded z
  · rw [excluded_abort F x b z e]
    simp
  · rw [← agree z e]
    exact h.resolve_left e

theorem observed_failure (hr : 23 ≤ r) (auth : F.result x = 0) :
    chance (fairBuffers r) (fun z => excluded z ∨ (emitted all F x b z).2.2.2 ≠ [b]) ≤
      ENNReal.ofReal (4391/10^18) :=
  charge F x b hr auth _ fun z hz => outside_equal F x b z hz all (fun _ _ => trivial)

theorem observed_wrong (r : ℕ) (auth : F.result x = 0) :
    (replyLaw F x b r all).toOuterMeasure (Wrong b) ≤ ENNReal.ofReal (43906/10^19) := by
  have h := reply_close F x b r all (fun _ _ => trivial) (Wrong b)
  rwa [no_wrong F x b r auth,zero_add] at h

def idealTranscript (r : ℕ) :=
  withKeys calendar_fits (machine admissible r) F x b
    (IdealKeys calendarProfile (extLaw calendar Extension.long 4) (some r))

theorem observed_tv (r : ℕ) :
    CloseTo (replyLaw F x b r all) (idealTranscript F x b r) (ENNReal.ofReal (304/10^7)) := by
  have h := compared self_covers r F x b
  rw [← checked_joint] at h
  refine ((reply_close F x b r all (fun _ _ => trivial)).trans h).mono ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

#print axioms charge
#print axioms observed_failure
#print axioms observed_wrong
#print axioms observed_tv
end Call

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
