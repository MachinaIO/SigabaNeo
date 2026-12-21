import PE.ExpLUT.Practical.PracticalProfiles
import Mathlib.Data.Nat.Bitwise

/-! Nonempty integer sampling tables for arbitrary Q64.64 centers.
The 70 literals are the output of gpu/explut_pe/preimage_tables.py.
Only their exact integer values matter to the positivity argument. -/

namespace AdvancedEncryption.ExpLUT.Practical.FinitePE
open BlockSampler BlockSampler.IntegerTable PreimageSampling SpectralSampler
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def factors : Factors := ![
  0xffffffffffffffff, 0xfffffffffffffffe, 0xfffffffffffffffc, 0xfffffffffffffff8,
  0xfffffffffffffff0, 0xffffffffffffffe0, 0xffffffffffffffc0, 0xffffffffffffff80,
  0xffffffffffffff00, 0xfffffffffffffe00, 0xfffffffffffffc00, 0xfffffffffffff800,
  0xfffffffffffff000, 0xffffffffffffe000, 0xffffffffffffc000, 0xffffffffffff8000,
  0xffffffffffff0000, 0xfffffffffffe0000, 0xfffffffffffc0000, 0xfffffffffff80000,
  0xfffffffffff00000, 0xffffffffffe00000, 0xffffffffffc00000, 0xffffffffff800000,
  0xffffffffff000000, 0xfffffffffe000000, 0xfffffffffc000000, 0xfffffffff8000000,
  0xfffffffff0000000, 0xffffffffe0000000, 0xffffffffc0000000, 0xffffffff80000000,
  0xffffffff00000000, 0xfffffffe00000001, 0xfffffffc00000007, 0xfffffff80000001f,
  0xfffffff00000007f, 0xffffffe0000001ff, 0xffffffc0000007ff, 0xffffff8000001fff,
  0xffffff0000007fff, 0xfffffe000001ffff, 0xfffffc000007ffff, 0xfffff800001fffff,
  0xfffff000007ffffd, 0xffffe00001ffffea, 0xffffc00007ffff55, 0xffff80001ffffaaa,
  0xffff00007fffd555, 0xfffe0001fffeaaab, 0xfffc0007fff5555f, 0xfff8001fffaaab55,
  0xfff0007ffd555fff, 0xffe001ffeaab5551, 0xffc007ff555fff77, 0xff801ffaab554445,
  0xff007fd55ffdde38, 0xfe01feab551127cb, 0xfc07f55ff77d2493, 0xf81fab5445aebc8a,
  0xf07d5fde38151e72, 0xe1eb51276c110c3c, 0xc75f7cf564105743, 0x9b4597e37cb04ff3,
  0x5e2d58d8b3bcdf1a, 0x22a555477f03973f, 0x04b0556e084f3d1d, 0x0015fc21041027ac,
  0x000001e355bbaee8, 0x000000000003908c]

private def lowProduct (w : ℕ) (i : Fin 70) :=
  if i.val < 63 then w * (factors i).val / unit else w

private theorem low_positive :
    0 < (List.finRange 70).foldl lowProduct (unit-1) := by
  decide +kernel

private theorem worst_case (a : ℕ) (ha : a < 2^63) (xs : List (Fin 70))
    (v w : ℕ) (h : v ≤ w) :
    xs.foldl lowProduct v ≤
      xs.foldl (fun y i => if a.testBit i.val then y * (factors i).val / unit else y) w := by
  induction xs generalizing v w with
  | nil => exact h
  | cons i xs ih =>
    apply ih
    dsimp only [lowProduct]
    by_cases hi : i.val < 63
    · rw [ite_eq_left hi]
      split
      · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
      · apply Nat.div_le_of_le_mul
        rw [Nat.mul_comm unit]
        exact Nat.mul_le_mul h (factors i).isLt.le
    · have ht := Nat.testBit_eq_false_of_lt
        (ha.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
      simpa only [hi, ht, Bool.false_eq_true, ↓reduceIte] using h

/-- The lower central bin has positive weight at any center. Its distance from
the raw center is strictly below one unit, so bits 63 and above are unused. -/
theorem validTable (A : Parameters) (hf : A.factors = factors) (hs : unit ≤ A.sigma) :
    Valid A := by
  have hu : 0 < unit := by decide
  have hi : unit^2 / A.sigma ≤ unit := by
    apply Nat.div_le_of_le_mul
    rw [sq]
    exact Nat.mul_le_mul_right _ hs
  have hd : (A.center / (unit:ℤ) * unit - A.center).natAbs < unit := by
    have h₁ := Int.ediv_mul_le A.center (show (unit:ℤ) ≠ 0 by omega)
    have h₂ := Int.lt_ediv_add_one_mul_self A.center (show (0:ℤ) < unit by omega)
    rw [add_mul, one_mul] at h₂
    omega
  let t := (A.center / (unit:ℤ) * unit - A.center).natAbs * (unit^2 / A.sigma) / unit
  have ht : t < unit := by
    apply (Nat.div_lt_iff_lt_mul hu).mpr
    exact (Nat.mul_le_mul_left _ hi).trans_lt (Nat.mul_lt_mul_of_pos_right hd hu)
  have ha : t*t / unit / 2 < 2^63 := by
    have h : t*t / unit < unit :=
      (Nat.div_lt_iff_lt_mul hu).mpr (Nat.mul_lt_mul_of_le_of_lt ht.le ht hu)
    unfold unit at *
    omega
  have hw : 0 < weight A (A.center / (unit:ℤ)) := by
    unfold weight
    dsimp only
    rw [ite_eq_right (show ¬t ≥ 10 * unit by omega), hf]
    exact low_positive.trans_le (worst_case _ ha _ _ _ le_rfl)
  have hp : 0 < half A := by unfold half; split <;> positivity
  have hb : 0 < bin A 0 := by
    simpa [bin, show (0:ℤ) ≠ 2 * (half A:ℤ) by omega] using hw
  exact hb.trans_le (Finset.single_le_sum (f := bin A) (fun _ _ => Nat.zero_le _)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

private theorem init {p : Params} (P : Profile p)
    (h : ConcreteTV.Surrogate P) (hf : P.gadget.f = 64)
    (hw : ∀ e : GPV.Event p, unit ≤ gadgetSigma P e) :
    Initialized P factors where
  grid := h.whiteGrid
  precision := hf
  seed_range := h.seed.ge
  seed := validTable _ rfl (by norm_num [seedParams, unit])
  rounding a := validTable _ rfl (by
    apply Nat.le_floor
    rw [h.rounding]
    norm_num [trapdoorStdDev, unit])
  gadget _ e _ := validTable _ rfl (hw e)

theorem noisySigma (e : GPV.Event smallNoisy) :
    unit ≤ gadgetSigma noisyProfile e ∧ gadgetSigma noisyProfile e < 8 * unit := by
  refine ConcreteRange.small_widths noisyProfile ?_ e
  change 4600 * unit ≤ ⌊(((1024+1 : ℚ) * trapdoorStdDev : ℚ) : ℝ) * unit⌋₊ ∧
    ⌊(((1024+1 : ℚ) * trapdoorStdDev : ℚ) : ℝ) * unit⌋₊ ≤ 4800 * unit
  exact ⟨Nat.le_floor (by norm_num [unit, trapdoorStdDev]),
    Nat.floor_le_of_le (by norm_num [unit, trapdoorStdDev])⟩

theorem noisyInitialized : Initialized noisyProfile factors :=
  init _ noisy_surrogate rfl (fun e => (noisySigma e).1)

theorem calendarSigma (e : GPV.Event calendar) :
    unit ≤ gadgetSigma calendarProfile e ∧ gadgetSigma calendarProfile e < 8 * unit := by
  refine ConcreteRange.calendar_widths _ ?_ e
  change 18000 * unit ≤ ⌊(((4096+1 : ℚ) * trapdoorStdDev : ℚ) : ℝ) * unit⌋₊ ∧
    ⌊(((4096+1 : ℚ) * trapdoorStdDev : ℚ) : ℝ) * unit⌋₊ ≤ 19000 * unit
  exact ⟨Nat.le_floor (by norm_num [unit, trapdoorStdDev]),
    Nat.floor_le_of_le (by norm_num [unit, trapdoorStdDev])⟩

theorem calendarInitialized : Initialized calendarProfile factors :=
  init _ calendar_surrogate rfl (fun e => (calendarSigma e).1)

private theorem sigma_eq {p q : Params} (P : Profile p) (Q : Profile q)
    (e : GPV.Event p) (f : GPV.Event q) (hs : P.gadgetStd = Q.gadgetStd)
    (hn : GPV.normSq p = GPV.normSq q) (hd : p.digitsPerLimb = q.digitsPerLimb)
    (hj : e.2.2.val = f.2.2.val) (ht : p.qPrimes.get e.1 = q.qPrimes.get f.1) :
    gadgetSigma P e = gadgetSigma Q f := by
  unfold gadgetSigma
  dsimp only
  rw [hs, hn, hj, ht, hd]

theorem smallSigma (e : GPV.Event small) :
    unit ≤ gadgetSigma smallProfile e ∧ gadgetSigma smallProfile e < 8 * unit := by
  obtain ⟨i,j,k⟩ := e
  have hs : noisyProfile.gadgetStd = smallProfile.gadgetStd :=
    Eq.trans (show noisyProfile.gadgetStd = (1024+1 : ℚ) * trapdoorStdDev from rfl) rfl
  rw [← sigma_eq noisyProfile smallProfile (i,j,k) (i,j,k) hs rfl rfl rfl rfl]
  exact noisySigma (i,j,k)

theorem smallInitialized : Initialized smallProfile factors :=
  init _ small_surrogate rfl (fun e => (smallSigma e).1)

#print axioms noisySigma
#print axioms calendarSigma
#print axioms smallSigma

#print axioms validTable
#print axioms noisyInitialized
#print axioms calendarInitialized
#print axioms smallInitialized
end
end AdvancedEncryption.ExpLUT.Practical.FinitePE
