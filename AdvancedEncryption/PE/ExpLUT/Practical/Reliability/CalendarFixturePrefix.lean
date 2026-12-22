import PE.ExpLUT.Practical.Reliability.CalendarFixtureStore

/-! The five-candidate fixture and both whole-column retry fixtures share every extension word and attempt zero. -/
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

variable {r : ℕ} {id : UInt64}

theorem small_address (s : Domain) {a : ℕ} (ha : a < limit 1 s) : a < 2^46 := by
  cases s with
  | setup => rw [limit,sizes.1] at ha;omega
  | key => exact ha.trans_le (by decide +kernel)
  | enc => rw [limit,sizes.2.1] at ha;omega

theorem replay (hr : r=23 ∨ r=64) (hi : id.toNat < 2^14) {s : Domain}
    {x y : ℕ} (hx : x < limit r s) (hy : y < limit 1 s) (he : translated r s x = y) :
    word r s id (UInt64.ofNat x) = word 1 s id (UInt64.ofNat y) := by
  have ha := small_address s hy
  have h₁ : (UInt64.ofNat x).toNat = x :=
    UInt64.toNat_ofNat_of_lt' (hx.trans (configuration (Or.inr hr) s))
  have h₂ : (UInt64.ofNat y).toNat = y :=
    UInt64.toNat_ofNat_of_lt' (hy.trans (configuration (Or.inl rfl) s))
  unfold word
  apply congrArg mix
  rw [← UInt64.toNat_inj,number_eq hr hi (by rwa [h₁]),
    single (by omega) (by rwa [h₂]),h₁,h₂,he,pack,Nat.mod_eq_of_lt ha,
    Nat.div_eq_of_lt ha,Nat.zero_mul,add_zero]

theorem old_extension (hr : r=23 ∨ r=64) (hi : id.toNat < 2^14)
    (c : Fin 5) (i : Fin E) :
    word r .key id (UInt64.ofNat (candidateStart c r+i.val)) =
      word 1 .key id (UInt64.ofNat (candidateStart c 1+i.val)) := by
  apply replay (x:=candidateStart c r+i.val) (y:=candidateStart c 1+i.val) (s:=.key)
    hr hi (between (r:=r) c i).1 (between (r:=1) c i).1
  rw [translated,ite_eq_left rfl]
  have hv := permute_address (r:=r) (.inl (c,i))
  rw [address,sorted] at hv
  rw [hv,candidateStart,columnEnd]
  unfold C E
  split <;> omega

theorem old_row (hr : r=23 ∨ r=64) (hi : id.toNat < 2^14)
    (i : Fin 256) (j : Fin B) :
    word r .key id (UInt64.ofNat (columnBase r i 0+j.val)) =
      word 1 .key id (UInt64.ofNat (columnBase 1 i 0+j.val)) := by
  let z : Fin r := ⟨0,by omega⟩
  apply replay (x:=columnBase r i 0+j.val) (y:=columnBase 1 i 0+j.val) (s:=.key) hr hi
  · exact (inside i z j).2.trans_le (Nat.le_add_right _ _)
  · exact (inside i (0 : Fin 1) j).2.trans_le (Nat.le_add_right _ _)
  rw [translated,ite_eq_left rfl]
  have hv := permute_address (r:=r) (.inr (i,z,j))
  simp only [address,sorted,z,ite_true] at hv
  rw [hv,columnBase,Nat.mul_one,Nat.add_zero]

#print axioms replay
#print axioms old_extension
#print axioms old_row

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
