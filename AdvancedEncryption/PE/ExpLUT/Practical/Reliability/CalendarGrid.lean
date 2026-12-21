import PE.ExpLUT.Practical.PackedRing.Launch
import PE.ExpLUT.Practical.PackedRing.Branch

/-! Check the launch extent before the CUDA grid conversion, including the short signed lift transform. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace CalendarTape
namespace Grid
open PackedRing

/-- Block arithmetic in the host wrapper, before conversion to unsigned.
A zero result is the no-op represented by an empty tile. -/
def blocks (t : ℕ) (c : ℤ) : Option UInt32 :=
  if c < 0 then none
  else if c.toNat > (2^31-1)/(t*16) then none
  else some (UInt32.ofNat (c.toNat*t*16))

theorem accepted {t c : ℕ} (ht : 0 < t) (hc : c*t*16 < 2^31) :
    blocks t c = some (UInt32.ofNat (c*t*16)) ∧
    (UInt32.ofNat (c*t*16)).toNat = c*t*16 := by
  have he : c ≤ (2^31-1)/(t*16) := by
    rw [Nat.le_div_iff_mul_le (by omega),← Nat.mul_assoc]
    omega
  rw [blocks,ite_eq_right (Int.natCast_nonneg c).not_gt,Int.toNat_natCast,
    ite_eq_right (not_lt.mpr he)]
  exact ⟨rfl,Nat.mod_eq_of_lt (by omega : c*t*16 < 2^32)⟩

theorem refused {t c : ℕ} (ht : 0 < t) (hc : 2^31 ≤ c*t*16) :
    blocks t c = none := by
  have he : c > (2^31-1)/(t*16) := by
    rw [gt_iff_lt,Nat.div_lt_iff_lt_mul (by omega),← Nat.mul_assoc]
    omega
  rw [blocks,ite_eq_right (Int.natCast_nonneg c).not_gt,Int.toNat_natCast,ite_eq_left he]

theorem budget {big : Bool} {c : ℕ} (hc : Budget big c) :
    blocks (width big) c = some (UInt32.ofNat (c*width big*16)) ∧
    (UInt32.ofNat (c*width big*16)).toNat = c*width big*16 :=
  accepted (by cases big <;> decide) (launch_size hc).2.1

theorem short {c : ℕ} (hc : c ≤ 265*30) :
    blocks 2 c = some (UInt32.ofNat (c*2*16)) ∧
    (UInt32.ofNat (c*2*16)).toNat = c*2*16 :=
  accepted (by decide) (by omega)

theorem wrapped (big : Bool) : blocks (width big) (2^28) = none := by
  cases big <;> decide

#print axioms budget
#print axioms short
#print axioms wrapped
end Grid

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
