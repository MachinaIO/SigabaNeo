import PE.ExpLUT.Practical.PackedRing.Convolution
import PE.ExpLUT.Practical.FastWords.SampleG
import PE.ExpLUT.Practical.FastWords.Width

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
open PreimageSampling FastWords

theorem lift_bound {q v t a : ℤ} (hq : 0 < q ∧ q < 2^24)
    (ht : |t*q - (-v)| ≤ 98*q)
    (ha : |a * 16777217 - (v+t*q)*4096| ≤ 98*16777217) :
    |a| ≤ 1000000 ∧ |v+t*q-a*4096| ≤ 1000000 := by
  simp only [abs_le] at *
  omega

abbrev zeroPlace : Place calendar := ⟨0,by decide⟩
abbrev onePlace : Place calendar := ⟨1,by decide⟩
def putLift (D : Draws calendar) (i : Tower) (r : Fin calendar.n) (t a : ℤ) :=
  GPV.write (i,r,onePlace) (GPV.write (i,r,zeroPlace) D t) a

def Reached (v : Compact.R calendar) (S : Draws calendar) :=
  ∀ (i : Tower) (r : Fin calendar.n), ∃ (D : Draws calendar) (t a : ℤ),
    Start D i r ∧ Drew calendar_geometry v (i,r,zeroPlace) D t ∧
    Drew calendar_geometry v (i,r,onePlace) (GPV.write (i,r,zeroPlace) D t) a ∧
    ∀ j, finishDigit v S i j r = finishDigit v (putLift D i r t a) i j r

theorem lift_reached {v : Compact.R calendar} {S : Draws calendar} (h : Reached v S)
    (i : Tower) (r : Fin calendar.n) (j : Place calendar) :
    |finishDigit v S i j r| ≤ 1000000 := by
  obtain ⟨D,t,a,hs,ht,ha,he⟩ := h i r
  have hu : onePlace.val ≠ 0 := by decide
  have hz : zeroPlace.val = 0 := rfl
  have hp := limits (q_valid (List.get_mem calendar.qPrimes i))
  have hd := digit_error hu ha
  rw [rest_lift hs hz] at hd
  change |a * 16777217 - (canonical v i r + t * ↑(calendar.qPrimes.get i))*4096| ≤
    98*16777217 at hd
  obtain ⟨h1,h0⟩ := lift_bound (by omega) (v := canonical v i r)
    (lift_error hz ht) hd
  rw [he,putLift]
  have hi := initial_digit (t := t) hz hs
  have hj : j.val < 2 := j.isLt
  rcases (show j=zeroPlace ∨ j=onePlace by
    have : onePlace.val = 1 := rfl
    rcases (show j.val=0 ∨ j.val=1 by omega) with h|h <;> [left; right] <;> apply Fin.ext <;> omega)
    with h|h
  · rw [h,finish_zero hz (by rw [other_digit hu (by decide : zeroPlace ≠ onePlace),hi]),
      rest_digit hu (hi onePlace),rest_lift hs hz]
    exact h0
  · rw [h,finishDigit,same_digit hu,ite_eq_right hu,add_zero]
    exact h1

def liftedDigits (v : Compact.R calendar) (S : Draws calendar) : Family := fun d r =>
  let ij := (layout calendar_algOK).symm d
  finishDigit v S ij.1 ij.2 r

theorem lifted_range {v : Compact.R calendar} {S : Draws calendar} (h : Reached v S) :
    Bounded (liftedDigits v S) 1000000 := fun _ _ => lift_reached h _ _ _

theorem generated_stack {T : Fin calendar.mBar → Family} {v : Compact.R calendar}
    {S : Draws calendar} (hT : ∀ r, Bounded (T r) 48) (h : Reached v S) (r : Fin calendar.mBar) :
    mapped calendar.q (signedConvolution (T r) (liftedDigits v S)) =
    (stack (p := calendar) (fun i j => mapped calendar.q (T i j)) (finish calendar_algOK v S)).1 r :=
  preimage_stack hT (lifted_range h) r

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
