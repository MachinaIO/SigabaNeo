import PE.ExpLUT.Practical.Reliability.CalendarFixtureTag

/-! Host MSB replies and generated lanes select the same deterministic regression tape at every valid address. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
set_option autoImplicit false
namespace Fixture
open Bus
set_option maxRecDepth 3200

variable {r : ℕ}

def bank (r : ℕ) : Bank := fun s id a =>
  emit (word r s id (UInt64.ofNat a))

def service (r : ℕ) (ids : Ids) : Channel r :=
  ⟨callback (bank r),ids,⟨bank r,callback_ok _ _ _⟩⟩

def generated (r : ℕ) (ids : Ids) (s : Domain) (a : ℕ) :=
  word r s (ids s) (UInt64.ofNat a)

/-- The regression callback targets and the source of device-generated
words use the same 64-bit pattern. -/
theorem fetch (r : ℕ) (ids : Ids) (s : Domain) {a : ℕ} (ha : a < limit r s) :
    Lookup.fetch (Bus.stage (service r ids).view s) a = generated r ids s a := by
  have hs := (service r ids).snapshot_eq (b:=bank r) (callback_ok _ _ _)
  rw [hs,stage_word _ _ ha]
  exact decode_emit _

theorem rectangle (r : ℕ) (ids : Ids) (s : Domain) (d : Read)
    (hg : d.guard (limit r s)) :
    ∃ m, read (callback (bank r)) r ⟨s,ids s,d⟩ = .ok m ∧
      ∀ i : d.Index, m (ordinal d i) = .ready (generated r ids s (d.word i)) := by
  obtain ⟨m,hm,he⟩ := (service r ids).reads s d hg
  exact ⟨m,hm,fun i => (he i).trans (congrArg Cell.ready (fetch _ _ _ (Read.inside hg i)))⟩

theorem configuration (hr : r=1 ∨ r=23 ∨ r=64) (s : Domain) :
    limit r s < 2^64 := by
  have ht : r ≤ 64 := by omega
  have := fits64 ht s
  omega

theorem position (hr : r=23 ∨ r=64) (s : Domain) (ids : Ids) (hi : (ids s).toNat < 2^14)
    {a : ℕ} (ha : a < limit r s) :
    generated r ids s a = mix (UInt64.ofNat (pack (tag s) (ids s).toNat (translated r s a))) := by
  have hw : (UInt64.ofNat a).toNat = a :=
    UInt64.toNat_ofNat_of_lt' (ha.trans (configuration (Or.inr hr) s))
  have hn := number_eq hr hi (s:=s) (a:=UInt64.ofNat a) (by rw [hw]; exact ha)
  rw [hw] at hn
  rw [← hn,UInt64.ofNat_toNat]
  rfl

#print axioms rectangle
#print axioms position

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
