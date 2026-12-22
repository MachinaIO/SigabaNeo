import PE.ExpLUT.Practical.Correctness.ProfileFiles

/-! End-to-end authorized failure under fair coins, charged against the decoded files themselves. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness.Listing
open SigabaNeo Cslib Cslib.Probability SigabaNeo.Lattices Compact PreimageSampling
open FinitePE BlockSampler CoinLoader ExpLUTSaved.Uniform
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3600
variable {p : Params}

noncomputable section
open Reliability SigabaNeo.Tape.Reject

def failure (H : Fits p) (F : FinitePE.BP p) (x : Attr p) (b : Bool) (file : Files) :=
  chance (joint file (wiring H F x b)) (fun y => y.2.2.2 ≠ [b])

theorem Contract.failure_eq {file : Files} {C : Core p} {H : Fits p}
    (h : Contract H file C) (F : FinitePE.BP p) (x : Attr p) (b : Bool) :
    failure H F x b file = failed H F x b C := by
  rw [failure,h.law,failed]

theorem small_rates (F : FinitePE.BP small) (x : Attr small) (b : Bool)
    (ha : F.result x = 0) :
    failure small_fits F x b smallPEFiles ≤ ENNReal.ofReal (1/62000) ∧
    failure small_fits F x b small23Files ≤ ENNReal.ofReal (1202/10^14) := by
  obtain ⟨u⟩ := Tables.universal_packet
  rw [(smallPE_generated u).2.2.failure_eq,(small23_generated u).2.2.failure_eq]
  exact small_closed F x b ha

theorem noisy_rates (F : FinitePE.BP smallNoisy) (x : Attr smallNoisy) (b : Bool)
    (ha : F.result x = 0) :
    failure noisy_fits F x b noisyPEFiles ≤ ENNReal.ofReal (1/62000) ∧
    ENNReal.ofReal (5885014697/10^22) ≤ failure noisy_fits F x b noisy23Files ∧
    failure noisy_fits F x b noisy23Files ≤ ENNReal.ofReal (126/10^13) := by
  obtain ⟨u⟩ := Tables.universal_packet
  rw [(noisyPE_generated u).2.2.failure_eq,(noisy23_generated u).2.2.failure_eq]
  exact noisy_closed F x b ha

theorem calendar_rates (F : FinitePE.BP calendar) (x : Attr calendar) (b : Bool)
    (ha : F.result x = 0) :
    ENNReal.ofReal (1/2) < failure calendar_fits F x b calendarPEFiles ∧
    failure calendar_fits F x b calendarFivePEFiles ≤ ENNReal.ofReal (977/1000) ∧
    failure calendar_fits F x b calendar23Files ≤ ENNReal.ofReal (4391/10^18) ∧
    failure calendar_fits F x b calendar64Files ≤ ENNReal.ofReal (4391/10^18) := by
  obtain ⟨u⟩ := Tables.universal_packet
  rw [(calendarPE_generated u).2.2.failure_eq,(calendarFivePE_generated u).2.2.failure_eq,
    (calendar23_generated u).2.2.failure_eq,(calendar64_generated u).2.2.failure_eq]
  exact calendar_closed F x b ha

#print axioms small_rates
#print axioms noisy_rates
#print axioms calendar_rates
end

end AdvancedEncryption.ExpLUT.Practical.Correctness.Listing
