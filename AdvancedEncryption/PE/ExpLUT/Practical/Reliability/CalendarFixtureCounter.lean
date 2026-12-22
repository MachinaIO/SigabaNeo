import PE.ExpLUT.Practical.Reliability.CalendarFixtureBytes

/-! Machine-word version of both the original and the split-address counter expression. -/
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

def tag : Domain → Fin 3
  | .setup => 0
  | .key => 1
  | .enc => 2

def base (s : Domain) (id : UInt64) :=
  ((UInt64.ofNat (tag s).val) <<< 62) ||| (id <<< 46)

def combine (d a : UInt64) :=
  d ||| ((a >>> 46) <<< 60) ||| (a &&& (((1:UInt64) <<< 46)-1))

theorem base_fields (s : Domain) {id : UInt64} (hi : id.toNat < 2^16) :
    (base s id).toNat = (tag s).val <<< 62 ||| id.toNat <<< 46 := by
  have hs := (tag s).isLt
  simp only [base,UInt64.toNat_or,UInt64.toNat_shiftLeft,UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show (tag s).val < 2^64 by omega),
    show (62:UInt64).toNat % 64 = 62 from rfl,
    show (46:UInt64).toNat % 64 = 46 from rfl,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show (tag s).val * 2^62 < 2^64 by omega),
    Nat.mod_eq_of_lt (show id.toNat * 2^46 < 2^64 by omega)]

theorem stage (s : Domain) {id : UInt64} (hi : id.toNat < 2^16) :
    (base s id >>> 62).toNat = (tag s).val := by
  have hb : id.toNat <<< 46 < 2^62 := by rw [Nat.shiftLeft_eq]; omega
  rw [UInt64.toNat_shiftRight,base_fields s hi,← Nat.shiftLeft_add_eq_or_of_lt hb,
    Nat.shiftRight_eq_div_pow,show (62:UInt64).toNat % 64 = 62 from rfl]
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq];omega

theorem combine_fields (s : Domain) {id a : UInt64} (hi : id.toNat < 2^14)
    (ha : a.toNat < 2^48) :
    (combine (base s id) a).toNat =
      pack (tag s) id.toNat a.toNat := by
  have ht : (a.toNat >>> 46) <<< 60 < 2^64 := by
    rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow];omega
  rw [combine,UInt64.toNat_or,UInt64.toNat_or,base_fields s (by omega),
    UInt64.toNat_shiftLeft,UInt64.toNat_shiftRight,UInt64.toNat_and,
    show (60:UInt64).toNat % 64 = 60 by rfl,show (46:UInt64).toNat % 64 = 46 by rfl,
    show (((1:UInt64) <<< 46)-1).toNat = 2^46-1 by rfl,Nat.mod_eq_of_lt ht]
  exact literal_fields (tag s) ⟨id.toNat,hi⟩ ⟨a.toNat,ha⟩

theorem old_fields (s : Domain) {id a : UInt64} (hi : id.toNat < 2^16)
    (ha : a.toNat < 2^46) :
    (base s id ||| a).toNat = (tag s).val*2^62+id.toNat*2^46+a.toNat := by
  have ht : id.toNat <<< 46 + a.toNat < 2^62 := by rw [Nat.shiftLeft_eq];omega
  rw [UInt64.toNat_or,base_fields s hi,Nat.or_assoc,← Nat.shiftLeft_add_eq_or_of_lt ha,
    ← Nat.shiftLeft_add_eq_or_of_lt ht,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.add_assoc]

#print axioms stage
#print axioms combine_fields
#print axioms old_fields

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
