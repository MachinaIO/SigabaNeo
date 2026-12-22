import PE.ExpLUT.Practical.Reliability.CalendarFixtureLayout

/-! The concrete three-stage regression counter has distinct addresses within one mode. This fact says nothing about fairness. -/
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

def translated (r : ℕ) (s : Domain) (a : ℕ) :=
  if s = Domain.key then permute r a else a

/-- The branch for addresses below the first column is included in shift. -/
def number (r : ℕ) (s : Domain) (id a : UInt64) :=
  let d := base s id
  if r=1 then d ||| a
  else combine d (if d >>> 62 = 1 then shift (UInt64.ofNat r) a else a)

def word (r : ℕ) (s : Domain) (id a : UInt64) := mix (number r s id a)

variable {r : ℕ} {s : Domain} {id a : UInt64}
theorem key_iff (hi : id.toNat < 2^16) :
    base s id >>> 62 = 1 ↔ s = Domain.key := by
  rw [← UInt64.toNat_inj,stage s hi]
  cases s <;> decide

theorem translated_lt (hr : r = 23 ∨ r = 64) (ha : a.toNat < limit r s) :
    translated r s a.toNat < 2^48 := shifted_bound hr s a ha

theorem number_eq (hr : r = 23 ∨ r = 64) (hi : id.toNat < 2^14)
    (ha : a.toNat < limit r s) :
    (number r s id a).toNat = pack (tag s) id.toNat (translated r s a.toNat) := by
  have he : (if base s id >>> 62 = 1 then shift (UInt64.ofNat r) a else a).toNat =
      translated r s a.toNat := by
    unfold translated
    by_cases hx : s = Domain.key
    · subst s
      rw [ite_eq_left ((key_iff (by omega : id.toNat < 2^16)).mpr rfl),ite_eq_left rfl,shift_eq hr a ha]
    · rw [ite_eq_right hx,ite_eq_right (mt (key_iff (by omega : id.toNat < 2^16)).mp hx)]
  rw [number,ite_eq_right (by omega : r ≠ 1),combine_fields _ hi,he]
  rw [he]
  exact translated_lt hr ha

theorem single (hi : id.toNat < 2^16) (ha : a.toNat < limit 1 s) :
    (number 1 s id a).toNat = (tag s).val*2^62+id.toNat*2^46+a.toNat := by
  rw [number,ite_eq_left rfl,old_fields _ hi]
  cases s with
  | setup => rw [limit,sizes.1] at ha;omega
  | key => exact ha.trans_le (by decide +kernel)
  | enc => rw [limit,sizes.2.1] at ha;omega

theorem tag_inj : Function.Injective tag := by
  intro x y
  cases x <;> cases y <;> decide

theorem translated_inj (hr : 0 < r) {x y : ℕ} (hx : x < limit r s) (hy : y < limit r s)
    (he : translated r s x = translated r s y) : x = y := by
  unfold translated at he
  by_cases hs : s = Domain.key
  · subst s
    rw [ite_eq_left rfl,ite_eq_left rfl] at he
    exact congrArg Fin.val ((permutation r hr).injective
      (show permutation r hr ⟨x,hx⟩ = permutation r hr ⟨y,hy⟩ from Fin.ext he))
  rw [ite_eq_right hs,ite_eq_right hs] at he
  exact he

theorem separate {s' : Domain} {id' a' : UInt64} (hr : r = 23 ∨ r = 64)
    (hi : id.toNat < 2^14) (hi' : id'.toNat < 2^14)
    (ha : a.toNat < limit r s) (ha' : a'.toNat < limit r s')
    (he : number r s id a = number r s' id' a') :
    s = s' ∧ id = id' ∧ a = a' := by
  rw [← UInt64.toNat_inj,number_eq hr hi ha,number_eq hr hi' ha'] at he
  obtain ⟨h₁,h₂,h₃⟩ := pack_injective (tag s) (tag s') ⟨_,hi⟩ ⟨_,hi'⟩
    ⟨_,translated_lt hr ha⟩ ⟨_,translated_lt hr ha'⟩ he
  have hs := tag_inj h₁
  subst s'
  exact ⟨rfl,UInt64.toNat_inj.mp (congrArg (fun i : Fin (2^14) => i.val) h₂),
    UInt64.toNat_inj.mp (translated_inj (by omega : 0<r) ha ha' (congrArg (fun x : Fin (2^48) => x.val) h₃))⟩

#print axioms single
#print axioms separate

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
