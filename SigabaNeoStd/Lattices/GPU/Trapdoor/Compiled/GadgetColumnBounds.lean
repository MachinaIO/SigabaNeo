import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetColumn
import SigabaNeoStd.Lattices.GPU.Trapdoor.Ranges

/-!
# Integer guards and accumulator sizes on reachable columns

The two instruction sequences test that the emitted signed digits
have magnitude at most 1024. The same bound also covers the last
remainder, which has no rejection step.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Column
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


open SigabaNeo.Lattices.Trapdoor.MP12 Profile Stream Geometric
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

variable {f : Tape} {i k l : ℕ} {x j : ℤ} {v : ZMod 2013265921}

def Bounded (i : ℕ) (x : ℤ) := |(x:ℝ)| ≤ 32 * G 2 * Real.sqrt (Digits.norm 2 i)

theorem scale : G 2 = 16 := by
  rw [gadget_eq,gadget_width]
  norm_num

theorem lift_bound (h : Sampling.Trace f (liftSlot v) k (some (j,l))) :
    |j| ≤ 129 ∧ Bounded 30 (Radix.liftTarget v j) := by
  have hp := lift_scale radix
  let := hp.ne
  have hj := proposal_support (h.support (lift_words v) rfl)
  refine ⟨?_,lift_range radix.g_pos v j (hj.trans (by gcongr; exact hp.lower))⟩
  rw [lift_width,Radix.liftCenter] at hj
  have small : (v.val:ℝ) < 2013265921 := by exact_mod_cast v.val_lt
  have lo : (0:ℝ) ≤ v.val := by positivity
  norm_num only [Nat.cast_ofNat] at hj
  rw [abs_le] at hj
  have b : |(j:ℝ)| ≤ 129 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact_mod_cast b

theorem digit_bound (hi : i < 30) (hx : Bounded (i+1) x)
    (h : Sampling.Trace f (digitSlot i hi x) k (some (j,l))) :
    |j| ≤ 1024 ∧ Bounded i (Digits.remaining 2 i x j) := by
  have hp := digit_scale radix i hi
  let := hp.ne
  have hj := proposal_support (h.support (digit_words i hi x) rfl)
  obtain ⟨a,b⟩ := digit_range radix.base radix.g_pos x j (i := i) hx
    (hj.trans (by gcongr; exact hp.lower))
  rw [scale] at a
  norm_num at a
  exact ⟨by exact_mod_cast a,b⟩

theorem Bounded.last (h : Bounded 0 x) : |x| ≤ 1024 := by
  rw [Bounded,scale,Digits.norm] at h
  norm_num at h
  exact le_trans (show |x| ≤ 512 by exact_mod_cast h) (by decide)

theorem Bounded.size (h : Bounded i x) (hi : i ≤ 30) : |x| < 2^41 := by
  have small := normAt_lt radix.base
    ((Nat.pow_le_pow_right (show 0 < 2 by decide) hi).trans_lt radix.minimal)
  have sq : Real.sqrt (Digits.norm 2 i) < 2^32 := by
    rw [← normAt_eq,Real.sqrt_lt' (by positivity)]
    norm_num
    exact_mod_cast lt_trans small (by norm_num : (2:ℕ)^63 < 18446744073709551616)
  rw [Bounded,scale] at h
  have b : |(x:ℝ)| < 2^41 := by linarith
  exact_mod_cast b

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Column
