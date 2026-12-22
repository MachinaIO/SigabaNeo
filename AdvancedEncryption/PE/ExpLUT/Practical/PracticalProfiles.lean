import PE.ExpLUT.Practical.ConcreteTV
import PE.ExpLUT.Practical.Proofs
import PE.ExpLUT.Practical.BoxGaussian

/-! Finite sampler parameters for the three compact profiles. The comparison
law depends on the trapdoor and is independent of the finite draw. -/

namespace AdvancedEncryption.ExpLUT.Practical.FinitePE

open PreimageSampling SpectralSampler ConcreteSpectral
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

variable {p : Params}

private def std (p : Params) : ℚ := (p.betaG + 1 : ℚ) * trapdoorStdDev
private def lattice (p : Params) := Real.sqrt (2 * Real.pi) * (std p : ℝ)

private theorem lattice_bounds (hb : 15 ≤ p.betaG) :
    8 * ((p.betaG : ℝ) + 1) ≤ lattice p ∧ lattice p ≤ 16 * p.betaG := by
  have hlo : 2 ≤ Real.sqrt (2 * Real.pi) :=
    Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
  have hhi : Real.sqrt (2 * Real.pi) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have ht : 4 ≤ (trapdoorStdDev : ℝ) ∧ (trapdoorStdDev : ℝ) ≤ 5 := by
    norm_num [trapdoorStdDev]
  have hb' : (15 : ℝ) ≤ p.betaG := by exact_mod_cast hb
  unfold lattice std
  push_cast
  rw [mul_left_comm]
  have hl := mul_le_mul hlo ht.1 (by norm_num) (by positivity)
  have hu := mul_le_mul hhi ht.2 (by linarith [ht.1]) (by norm_num)
  constructor
  · rw [mul_comm 8]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (p.betaG:ℝ) + 1)).trans
      (by linarith)

private theorem ratio (hb : 15 ≤ p.betaG) (n : ℕ) (d : ℝ) (hd : 0 < d)
    (hl : d^2 ≤ ((p.betaG : ℝ)+1)^2 * n)
    (hu : (p.betaG : ℝ)^2 * n ≤ 16*d^2) :
    8 ≤ lattice p * Real.sqrt n / d ∧ lattice p * Real.sqrt n / d ≤ 64 := by
  obtain ⟨a,b⟩ := lattice_bounds hb
  have low : d ≤ ((p.betaG:ℝ)+1) * Real.sqrt n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hl
  have high : p.betaG * Real.sqrt n ≤ 4*d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
    norm_num
    exact hu
  rw [le_div_iff₀ hd, div_le_iff₀ hd]
  exact ⟨(mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ) ≤ 8)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right a (by positivity)),
    (mul_le_mul_of_nonneg_right b (Real.sqrt_nonneg _)).trans (by linarith)⟩

private theorem growth (p : Params) (j : ℕ) :
    GPV.normSq p (j+1) = GPV.normSq p j * p.betaG^2 + 1 := by
  rw [GPV.normSq, GPV.normSq, Finset.sum_range_succ', Finset.sum_mul]
  simp [Nat.mul_add, pow_add]

private def LiftBounds (p : Params) : Prop :=
  ∀ q ∈ p.qPrimes, 0 < q ∧
    q^2 ≤ (p.betaG+1)^2 * GPV.normSq p (p.digitsPerLimb-1) ∧
    p.betaG^2 * GPV.normSq p (p.digitsPerLimb-1) ≤ 16*q^2

private theorem widths (hb : 15 ≤ p.betaG) (hq : LiftBounds p) (e : GPV.Event p) :
    8 ≤ GPV.width (lattice p) e ∧ GPV.width (lattice p) e ≤ 64 := by
  unfold GPV.width
  dsimp only
  split
  · obtain ⟨hp,hl,hu⟩ := hq _ (List.get_mem _ e.1)
    exact ratio hb _ _ (by exact_mod_cast hp) (by exact_mod_cast hl) (by exact_mod_cast hu)
  · rename_i hj
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [hj, Nat.succ_sub_one]
    have hn : (1:ℝ) ≤ GPV.normSq p j := by
      have h : 1 ≤ GPV.normSq p j := by
        rw [GPV.normSq, Finset.sum_range_succ']
        simp
      exact_mod_cast h
    refine ratio hb _ _ (Real.sqrt_pos.mpr (by rw [growth]; positivity)) ?_ ?_
    · rw [Real.sq_sqrt (by positivity), growth]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p.betaG) (Nat.cast_nonneg (GPV.normSq p j))]
    · rw [Real.sq_sqrt (by positivity), growth]
      push_cast
      nlinarith [mul_nonneg (sq_nonneg (p.betaG:ℝ)) (Nat.cast_nonneg (GPV.normSq p j))]

private def gadget (hb : 15 ≤ p.betaG) (hq : LiftBounds p) : GPV.Config p where
  s := lattice p
  f := 64
  c := 512
  k := 128
  M := 64
  hw e := (by norm_num : (1:ℝ) ≤ 8).trans (widths hb hq e).1
  hc e := by
    have h : Real.sqrt 64 = 8 := by
      rw [show (64 : ℝ) = 8^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 8)]
    norm_num [h]
    linarith [(widths hb hq e).2]

/-- The direct embedding table. Compute odd powers modulo 2N, reduce to
the first quadrant and rotate by exact quarter turns as in makeRoots. -/
def quantizedRoots (p : Params) (depth : ℕ) (j i : Fin p.n) : ℂ :=
  let t := ((2*j.val+1)*i.val) % (2*p.n)
  Complex.I^(t / (p.n/2)) * power (t % (p.n/2)) (primitive depth)

def idealRoots (p : Params) (depth : ℕ) (j i : Fin p.n) : ℂ :=
  let t := ((2*j.val+1)*i.val) % (2*p.n)
  Complex.I^(t / (p.n/2)) * exactRoot depth ^ (t % (p.n/2))

private def profile (ok : p.AlgOK) (hb : 15 ≤ p.betaG) (hq : LiftBounds p)
    (depth : ℕ) (reference : Trap p → PMF (Column p)) : Profile p where
  ok := ok
  gadget := gadget hb hq
  gadgetStd := std p
  gadgetPos := by unfold std trapdoorStdDev; positivity
  widthEq := rfl
  roundingStd := trapdoorStdDev
  roundingPos := by unfold trapdoorStdDev; positivity
  grid := 48
  seedCut := 24 * 2^48
  roundCut := 128
  tailIndex := 64
  roots := quantizedRoots p depth
  reference := reference

private theorem smallLift : LiftBounds small := by
  norm_num [LiftBounds, small, Params.digitsPerLimb, GPV.normSq, Finset.sum_range_succ]

private theorem noisyLift : LiftBounds smallNoisy := smallLift

private theorem calendarLift : LiftBounds calendar := by
  norm_num [LiftBounds, calendar, Params.digitsPerLimb, GPV.normSq, Finset.sum_range_succ]

def smallProfile : Profile small :=
  profile small_algOK (by decide) smallLift 3
    (@BoxGaussian.reference small ⟨by decide +kernel⟩ (std small))
def noisyProfile : Profile smallNoisy :=
  profile smallNoisy_algOK (by decide) noisyLift 3
    (@BoxGaussian.reference smallNoisy ⟨by decide +kernel⟩ (std smallNoisy))
def calendarProfile : Profile calendar :=
  profile calendar_algOK (by decide) calendarLift 14
    (@BoxGaussian.reference calendar ⟨by decide +kernel⟩ (std calendar))

theorem small_gpv_width (e : GPV.Event small) : 8 ≤ GPV.width smallProfile.gadget.s e :=
  (widths (by decide) smallLift e).1

theorem noisy_gpv_width (e : GPV.Event smallNoisy) : 8 ≤ GPV.width noisyProfile.gadget.s e :=
  (widths (by decide) noisyLift e).1

theorem calendar_gpv_width (e : GPV.Event calendar) : 8 ≤ GPV.width calendarProfile.gadget.s e :=
  (widths (by decide) calendarLift e).1

theorem small_surrogate : ConcreteTV.Surrogate smallProfile :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem noisy_surrogate : ConcreteTV.Surrogate noisyProfile :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem calendar_surrogate : ConcreteTV.Surrogate calendarProfile :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem table (ok : p.AlgOK) (hb : 15 ≤ p.betaG) (hq : LiftBounds p)
    (d : ℕ) (hd : d ≤ 14) (hn : 2 ≤ p.n ∧ p.n ≤ 32768) (ref : Trap p → PMF (Column p)) :
    TableOK (profile ok hb hq d ref) (idealRoots p d) := by
  intro j i
  unfold idealRoots
  change ‖quantizedRoots p d j i - _‖ ≤ _
  unfold quantizedRoots
  dsimp only
  exact table_error hd ((Nat.mod_lt _ (by omega : 0 < p.n / 2)).le.trans (by omega)) _

theorem small_table : TableOK smallProfile (idealRoots small 3) :=
  table _ _ _ _ (by decide) (by decide) _
theorem noisy_table : TableOK noisyProfile (idealRoots smallNoisy 3) :=
  table _ _ _ _ (by decide) (by decide) _
theorem calendar_table : TableOK calendarProfile (idealRoots calendar 14) :=
  table _ _ _ _ (by decide) (by decide) _

#print axioms smallProfile
#print axioms noisyProfile
#print axioms calendarProfile
#print axioms small_gpv_width
#print axioms noisy_gpv_width
#print axioms calendar_gpv_width
#print axioms small_surrogate
#print axioms noisy_surrogate
#print axioms calendar_surrogate
#print axioms small_table
#print axioms noisy_table
#print axioms calendar_table
end
end AdvancedEncryption.ExpLUT.Practical.FinitePE
