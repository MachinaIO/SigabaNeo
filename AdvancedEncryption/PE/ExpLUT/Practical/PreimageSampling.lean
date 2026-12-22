import PE.ExpLUT.Practical.RnsGadget
import PE.ExpLUT.Practical.CDT

/-!
# Peikert sampling for ring rows

Use the row of TrapGen before its lift to the publication modulus.  Separate the
exact equation in the quotient ring from distributional requirements on the
perturbation and gadget samplers. The latter concern joint laws.
-/

namespace AdvancedEncryption.ExpLUT.Practical.PreimageSampling

open Cslib Cslib.Probability SigabaNeo.Lattices SigabaNeo.Foundations
open Compact SamplerError
open scoped ENNReal

noncomputable section

abbrev Left (p : Params) := Fin p.mBar → R p
abbrev Digits (p : Params) := Fin p.tau → R p
abbrev Column (p : Params) := Left p × Digits p

structure Input (p : Params) where
  a : Left p
  T : Trap p
  u : R p

variable {p : Params} (I : Input p)

/-- The right block of the published row, before lifting. -/
def right (j : Fin p.tau) : R p :=
  (fun k => if k.val = 0 then (crtWeight p j : ZMod p.q) else 0) -
    ∑ i, negacyclicMul (I.a i) (I.T i j)

/-- Multiplication by the block row [a | G − a T]. -/
def row (x : Column p) : R p :=
  (∑ i, negacyclicMul (I.a i) (x.1 i)) + ∑ j, negacyclicMul (right I j) (x.2 j)

def G (z : Digits p) : R p := ∑ j : Fin p.tau, (crtWeight p j : ZMod p.q) • z j

def stack (T : Trap p) (z : Digits p) : Column p :=
  (fun i => ∑ j, negacyclicMul (T i j) (z j), z)

theorem row_add (x y : Column p) : row I (x + y) = row I x + row I y := by
  simp only [row, Prod.fst_add, Prod.snd_add, Pi.add_apply, negacyclicMul_add,
    Finset.sum_add_distrib]
  abel

private theorem constant_mul (w : ZMod p.q) (z : R p) :
    negacyclicMul (fun k => if k.val = 0 then w else 0) z = w • z := by
  have he : (fun k : Fin p.n => if k.val = 0 then w else 0) =
      w • (1 : Negacyclic (ZMod p.q) p.n).coeffs := by
    funext k
    simp only [Pi.smul_apply, Negacyclic.coeffs_one, smul_eq_mul]
    split <;> simp
  rw [he, smul_negacyclicMul, Negacyclic.one_negacyclicMul]

/-- The trapdoor relation in the negacyclic ring, including the CRT weights. -/
theorem row_stack (z : Digits p) : row I (stack I.T z) = G z := by
  simp only [row, right, stack, sub_negacyclicMul, sum_negacyclicMul, negacyclicMul_sum,
    negacyclicMul_assoc, constant_mul, Finset.sum_sub_distrib, G]
  rw [Finset.sum_comm]
  abel

section Towers

abbrev Tower (p : Params) := Fin p.qPrimes.length
abbrev Place (p : Params) := Fin p.digitsPerLimb

/-- A transcript of the integer lift t and backwards digit draws. The entry
for place zero is ignored. Arbitrary correlations between draws are allowed. -/
structure Draws (p : Params) where
  t : Tower p → Fin p.n → ℤ
  a : Tower p → Place p → Fin p.n → ℤ

def liftValue (v : R p) (d : Draws p) (i : Tower p) (k : Fin p.n) : ℤ :=
  let l := p.qPrimes.get i
  (((v k).val : ZMod l).val : ℤ) + (l : ℤ) * d.t i k

/-- Accumulate the remainder h after subtracting all chosen higher digits.
The order of these exact integer subtractions has no effect. -/
def finishDigit (v : R p) (d : Draws p) (i : Tower p) (j : Place p) (k : Fin p.n) : ℤ :=
  d.a i j k + if j.val = 0 then
    liftValue v d i k - ∑ e : Place p, (p.betaG : ℤ)^e.val * d.a i e k
  else 0

theorem digit_sum (hd : 0 < p.digitsPerLimb) (v : R p) (d : Draws p)
    (i : Tower p) (k : Fin p.n) :
    ∑ j : Place p, (p.betaG : ℤ)^j.val * finishDigit v d i j k = liftValue v d i k := by
  simp only [finishDigit, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single (s := Finset.univ) (f := fun j : Place p =>
    (p.betaG : ℤ)^j.val * if j.val = 0 then
      liftValue v d i k - ∑ e : Place p, (p.betaG : ℤ)^e.val * d.a i e k
    else 0) (⟨0, hd⟩ : Place p)]
  · simp
  · intro j _ hj
    simp [show j.val ≠ 0 from fun h => hj (Fin.ext h)]
  · simp

private theorem annihilate (i : Tower p) :
    idempotent p (p.qPrimes.get i) * (p.qPrimes.get i : ZMod p.q) = 0 := by
  have h : p.qPrimes.get i ∣ p.q := List.dvd_prod (p.qPrimes.get_mem i)
  unfold idempotent
  dsimp only
  rw [mul_right_comm, ← Nat.cast_mul, Nat.div_mul_cancel h, ZMod.natCast_self, zero_mul]

def layout (h : p.AlgOK) : Tower p × Place p ≃ Fin p.tau :=
  finProdFinEquiv.trans (finCongr h.2.2.2.2.2.1.symm)

def finish (h : p.AlgOK) (v : R p) (d : Draws p) : Digits p := fun j k =>
  let ie := (layout h).symm j
  finishDigit v d ie.1 ie.2 k

theorem G_finish (h : p.AlgOK) (v : R p) (d : Draws p) : G (finish h v d) = v := by
  have hd : 0 < p.digitsPerLimb := by
    have h2 := h.2.1.2.2.2.1
    exact Nat.div_pos (by omega) h.2.2.1
  unfold G
  rw [← (layout h).sum_comp, Fintype.sum_prod_type]
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, finish, Equiv.symm_apply_apply]
  have old := reconstruct_crt h.2.1 h.2.2.1 h.2.2.2.2.1 v k
  simp_rw [reconstruct_tower h.2.1 h.2.2.1 h.2.2.2.2.1] at old
  refine Eq.trans ?_ old
  refine Finset.sum_congr rfl fun i _ => ?_
  change ∑ j : Place p, (crtWeight p (position p i j) : ZMod p.q) *
    (finishDigit v d i j k : ZMod p.q) = _
  simp_rw [weight_eq, mul_assoc, ← Finset.mul_sum]
  have e := congrArg (fun t : ℤ => (t : ZMod p.q)) (digit_sum hd v d i k)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, liftValue,
    Int.cast_add] at e
  rw [e, mul_add, ← mul_assoc, annihilate, zero_mul, add_zero]
  let l := p.qPrimes.get i
  let _ : NeZero l := ⟨(h.2.1.2.2.2.2.2.2 l (List.mem_append_left _
    (p.qPrimes.get_mem i))).1.ne_zero⟩
  let y := ((v k).val : ZMod l)
  have hdvd : (l : ℤ) ∣ (y.val : ℤ) - y.valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.coe_valMinAbs, sub_self]
  obtain ⟨a, ha⟩ := hdvd
  have hq := congrArg (fun t : ℤ => (t : ZMod p.q)) ha
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at hq
  apply sub_eq_zero.mp
  rw [← mul_sub, hq, ← mul_assoc, annihilate, zero_mul]

end Towers

def representative (v : R p) : Digits p := fun j => dec p j v

abbrev GadgetSampler (p : Params) := R p → PMF (Digits p)
abbrev Transcript (p : Params) := R p → PMF (Draws p)

/-- Complete the sampled CRT tower lifts and backwards draws. -/
def sampleG (h : p.AlgOK) (seed : Transcript p) (v : R p) : PMF (Digits p) :=
  (seed v).map (finish h v)

theorem sampleG_exact (h : p.AlgOK) (seed : Transcript p) (v : R p)
    {z : Digits p} (hz : z ∈ (sampleG h seed v).support) : G z = v := by
  obtain ⟨w, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  exact G_finish h v w

def syndrome (y : Column p) := I.u - row I y

/-- The perturbation is drawn first. The gadget call depends on its syndrome. -/
def run (perturb : PMF (Column p)) (g : GadgetSampler p) : PMF (Column p) :=
  perturb.bind fun y => (g (syndrome I y)).map fun z => y + stack I.T z

def samplePre (h : p.AlgOK) (perturb : PMF (Column p)) (seed : Transcript p) : PMF (Column p) :=
  run I perturb (sampleG h seed)

theorem preimage_eq {y : Column p} {z : Digits p} (hz : G z = syndrome I y) :
    row I (y + stack I.T z) = I.u := by
  rw [row_add, row_stack, hz, syndrome]
  abel

theorem samplePre_exact (h : p.AlgOK) (perturb : PMF (Column p)) (seed : Transcript p)
    {x : Column p} (hx : x ∈ (samplePre I h perturb seed).support) : row I x = I.u := by
  obtain ⟨y, _, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  exact preimage_eq I (sampleG_exact h seed _ hz)

section MultipleRows

/-- A joint draw for H target polynomials with a shared left block. -/
abbrev Block (p : Params) (H : ℕ) := Left p × (Fin H → Digits p)

variable {H : ℕ} (A : Fin H → Left p) (T : Fin H → Trap p) (u : Fin H → R p)

def blockRow (x : Block p H) (r : Fin H) : R p :=
  (∑ i, negacyclicMul (A r i) (x.1 i)) + ∑ b, ∑ j : Fin p.tau,
    negacyclicMul ((if b = r then
      (fun k => if k.val = 0 then (crtWeight p j : ZMod p.q) else 0) else (0 : R p)) -
      ∑ i, negacyclicMul (A r i) (T b i j)) (x.2 b j)

def blockStack (z : Fin H → Digits p) : Block p H :=
  (fun i => ∑ b, ∑ j, negacyclicMul (T b i j) (z b j), z)

theorem block_add (y : Block p H) (z : Fin H → Digits p) (r : Fin H) :
    blockRow A T (y + blockStack T z) r = blockRow A T y r + G (z r) := by
  have add (x : Block p H) :
      blockRow A T (y + x) r = blockRow A T y r + blockRow A T x r := by
    simp only [blockRow, Prod.fst_add, Prod.snd_add, Pi.add_apply, negacyclicMul_add,
      Finset.sum_add_distrib]
    abel
  rw [add]
  congr 1
  simp only [blockRow, blockStack, sub_negacyclicMul, sum_negacyclicMul, negacyclicMul_sum,
    negacyclicMul_assoc, Finset.sum_sub_distrib]
  have key : ∀ b : Fin H, (∑ j : Fin p.tau, negacyclicMul (if b = r then
      (fun k => if k.val = 0 then (crtWeight p j : ZMod p.q) else 0) else (0 : R p))
      (z b j)) = if b = r then G (z r) else 0 := by
    intro b
    by_cases hb : b = r
    · simp [hb, constant_mul, G]
    · simp [hb]
  simp_rw [key, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  have cancel (b : Fin H) :
      (∑ i, ∑ j, negacyclicMul (A r i) (negacyclicMul (T b i j) (z b j))) =
      ∑ j, ∑ i, negacyclicMul (A r i) (negacyclicMul (T b i j) (z b j)) :=
    Finset.sum_comm
  simp_rw [cancel]
  abel

/-- Deterministic output given the joint perturbation and the transcripts
of all H gadget calls. No row independence is needed for exactness. -/
def blockSamplePre (h : p.AlgOK) (y : Block p H) (d : Fin H → Draws p) : Block p H :=
  y + blockStack T fun r => finish h (u r - blockRow A T y r) (d r)

theorem block_exact (h : p.AlgOK) (y : Block p H) (d : Fin H → Draws p) :
    blockRow A T (blockSamplePre A T u h y d) = u := by
  funext r
  rw [blockSamplePre, block_add, G_finish]
  abel

end MultipleRows

def fiber : Set (Column p) := {x | row I x = I.u}

def gFiber (v : R p) : Set (Digits p) := {z | G z = v}

/-- On a solution x, the perturbation for a fixed z is uniquely determined.
The syndrome then equals Gz, so no conditioning probability depends on x. -/
theorem run_apply (perturb : PMF (Column p)) (g : GadgetSampler p)
    {x : Column p} (hx : x ∈ fiber I) :
    run I perturb g x = ∑' z, perturb (x - stack I.T z) * g (G z) z := by
  classical
  change row I x = I.u at hx
  simp only [run, PMF.bind_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun z => ?_
  have hs : syndrome I (x - stack I.T z) = G z := by
    unfold syndrome
    have ha := row_add I (x - stack I.T z) (stack I.T z)
    rw [sub_add_cancel, hx, row_stack] at ha
    exact sub_eq_iff_eq_add'.mpr ha
  rw [tsum_eq_single (x - stack I.T z), hs, sub_add_cancel, ite_eq_left rfl]
  intro y hy
  rw [ite_eq_right, mul_zero]
  exact fun he => hy ((eq_sub_iff_add_eq).mpr he.symm)

def idealG (base : PMF (Digits p))
    (h : ∀ v, ∃ z ∈ gFiber v, z ∈ base.support) : GadgetSampler p :=
  fun v => base.filter (gFiber v) (h v)

/-- Unconditioned convolution of the perturbation with the image of the
independent gadget noise. -/
def convolution (T : Trap p) (perturb : PMF (Column p)) (base : PMF (Digits p)) :
    PMF (Column p) := perturb.bind fun y => base.map fun z => y + stack T z

theorem convolution_apply (T : Trap p) (perturb : PMF (Column p)) (base : PMF (Digits p))
    (x : Column p) : convolution T perturb base x = ∑' z, perturb (x - stack T z) * base z := by
  classical
  simp only [convolution, PMF.bind_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun z => ?_
  rw [tsum_eq_single (x - stack T z), sub_add_cancel, ite_eq_left rfl]
  intro y hy
  rw [ite_eq_right, mul_zero]
  exact fun he => hy ((eq_sub_iff_add_eq).mpr he.symm)

/-- Distributional reduction for ideal gadget coset sampling. The hypotheses
are an upper bound K on *unconditioned* gadget syndrome masses, and a lower
bound on the unconditioned convolution along the target fiber. -/
theorem ideal_tv (perturb : PMF (Column p)) (base : PMF (Digits p))
    (target : PMF (Column p)) (hg : ∀ v, ∃ z ∈ gFiber v, z ∈ base.support)
    (ht : ∃ x ∈ fiber I, x ∈ target.support) {δ : ℝ} (hδ : 0 ≤ δ)
    {K : ℝ≥0∞} (hK : ∀ v, base.toOuterMeasure (gFiber v) ≤ K)
    (hconv : ∀ x ∈ fiber I, ENNReal.ofReal (1 - δ) * (target x * (target.toOuterMeasure
      (fiber I))⁻¹) ≤ convolution I.T perturb base x * K⁻¹) :
    CloseTo (run I perturb (idealG base hg)) (target.filter (fiber I) ht)
      (ENNReal.ofReal δ) := by
  refine CloseTo.of_le_apply hδ fun x => ?_
  by_cases hx : x ∈ fiber I
  · rw [PMF.filter_apply, Set.indicator_of_mem hx, ← PMF.toOuterMeasure_apply, run_apply I _ _ hx]
    refine (hconv x hx).trans ?_
    rw [convolution_apply, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun z => ?_
    rw [idealG, PMF.filter_apply, Set.indicator_of_mem (show z ∈ gFiber (G z) from rfl),
      ← PMF.toOuterMeasure_apply, mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right (ENNReal.inv_le_inv.mpr (hK _)) _) _
  · rw [PMF.filter_apply_eq_zero_of_notMem ht hx, mul_zero]
    exact zero_le

namespace GPV

/-- Place zero labels the lift. The remaining places are visited from
largest to smallest, independently in each (tower, coefficient) pair. -/
abbrev Event (p : Params) := Tower p × Fin p.n × Place p

def schedule (p : Params) : List (Event p) :=
  List.ofFn fun k : Fin (p.qPrimes.length * (p.n * p.digitsPerLimb)) =>
    let (i, r) := (finProdFinEquiv (m := p.qPrimes.length) (n := p.n * p.digitsPerLimb)).symm k
    let (j, e) := (finProdFinEquiv (m := p.n) (n := p.digitsPerLimb)).symm r
    (i, j, if he : e.val = 0 then e else ⟨p.digitsPerLimb - e.val, by omega⟩)

theorem schedule_length (h : p.AlgOK) : (schedule p).length = p.n * p.tau := by
  simp only [schedule, List.length_ofFn, h.2.2.2.2.2.1]
  exact Nat.mul_left_comm _ _ _

def normSq (p : Params) (i : ℕ) := ∑ j ∈ Finset.range (i + 1), p.betaG ^ (2*j)

/-- Exact lattice widths before numerical evaluation. The input s uses
the lattice convention, i.e. the standard deviation times √(2π). -/
def width (s : ℝ) (e : Event p) : ℝ :=
  let j := e.2.2.val
  if j = 0 then
    s * Real.sqrt (normSq p (p.digitsPerLimb - 1)) / p.qPrimes.get e.1
  else
    s * Real.sqrt (normSq p (j-1)) / Real.sqrt (normSq p j)

/-- Truncate the rational conditional center toward zero. Unvisited
places start at zero and hence do not enter the residual. -/
def center (v : R p) (f : ℕ) (e : Event p) (d : Draws p) : ℤ :=
  let (i, k, j) := e
  let l := p.qPrimes.get i
  if j.val = 0 then
    Int.tdiv (-(((v k).val : ZMod l).val : ℤ) * 2 ^ f) l
  else
    let r := liftValue v d i k - ∑ b : Place p, (p.betaG : ℤ)^b.val * d.a i b k
    Int.tdiv (r * (p.betaG : ℤ)^j.val * 2 ^ f) (normSq p j.val)

def write (e : Event p) (d : Draws p) (z : ℤ) : Draws p :=
  let (i, k, j) := e
  if j.val = 0 then
    { d with t := Function.update d.t i (Function.update (d.t i) k z) }
  else
    let x := Function.update (d.a i) j (Function.update (d.a i j) k z)
    { d with a := Function.update d.a i x }

def steps (law : Event p → Draws p → PMF ℤ) : List (Event p) → Draws p → PMF (Draws p)
  | [], d => PMF.pure d
  | e :: es, d => (law e d).bind fun z => steps law es (write e d z)

theorem steps_tv {a b : Event p → Draws p → PMF ℤ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ e d, CloseTo (a e d) (b e d) (ENNReal.ofReal δ)) (es : List (Event p)) (d : Draws p) :
    CloseTo (steps a es d) (steps b es d) (ENNReal.ofReal (es.length * δ)) := by
  induction es generalizing d with
  | nil => simpa only [steps, List.length_nil, Nat.cast_zero, zero_mul, ENNReal.ofReal_zero]
      using CloseTo.refl (PMF.pure d)
  | cons e es ih =>
    rw [steps, steps, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm,
      ENNReal.ofReal_add hδ (by positivity)]
    exact (h e d).bind fun z _ => ih (write e d z)

structure Config (p : Params) where
  s : ℝ
  f : ℕ
  c : ℕ
  k : ℕ
  M : ℕ
  hw : ∀ e : Event p, 1 ≤ width s e
  hc : ∀ e : Event p, width s e * Real.sqrt M ≤ c

variable (C : Config p)

theorem positive (e : Event p) : 0 < width C.s e := lt_of_lt_of_le zero_lt_one (C.hw e)

def transcript : Transcript p := fun v =>
  steps (fun e d => CDT.roundDraw (positive C e) (center v C.f e d) C.f C.c C.k)
    (schedule p) ⟨0, 0⟩

def reference : Transcript p := fun v =>
  steps (fun e d => CDT.roundIdeal (positive C e) (center v C.f e d) C.f)
    (schedule p) ⟨0, 0⟩

def error : ℝ := (p.n * p.tau : ℕ) * (CDT.quant C.c C.k + 6 * (1 / 4 : ℝ)^C.M)

theorem error_nonneg : 0 ≤ error C :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg (CDT.quant_nonneg _ _) (by positivity))

/-- The chain pays once per coefficient and RNS digit, including the lift.
Centers depend on earlier output, so this is a sequential bound. -/
theorem sampleG_tv (h : p.AlgOK) (v : R p) :
    CloseTo (sampleG h (transcript C) v) (sampleG h (reference C) v)
      (ENNReal.ofReal (error C)) := by
  rw [error, ← schedule_length h]
  exact (steps_tv (add_nonneg (CDT.quant_nonneg C.c C.k) (by positivity :
      0 ≤ 6 * (1 / 4 : ℝ)^C.M))
    (fun e d => CDT.round_tv (positive C e) (center v C.f e d) C.f C.c C.k C.M
      (C.hw e) (C.hc e)) (schedule p) ⟨0, 0⟩).map (finish h v)

end GPV

section Numerical

abbrev Coordinate (p : Params) := (Fin p.mBar ⊕ Fin p.tau) × Fin p.n

def pack (x : Coordinate p → ZMod p.q) : Column p :=
  (fun i j => x (.inl i, j), fun i j => x (.inr i, j))

/-- Each input seed is an integer Gaussian reduced modulo m. The transform
uses the same deterministic decoding, factor and spectral transforms in
both CDT hybrids. Its output is a vector of fixed-point integer centers. -/
structure Scheme (p : Params) where
  ok : p.AlgOK
  d : ℕ
  m : ℕ
  hm : NeZero m
  seedStd : ℚ
  seedCut : ℕ
  bits : ℕ
  transform : (Fin d → ZMod m) → Coordinate p → ℤ
  f : ℕ
  width : ℝ
  pos : 0 < width
  roundCut : ℕ
  M : ℕ
  transcript : Transcript p
  gadgetStd : ℚ
  gadgetPos : 0 < gadgetStd
  perturbation : PMF (Column p)
  residual : ℝ

variable (S : Scheme p) [NeZero p.q]

def roundAll (a : Coordinate p → ℤ) (law : ℤ → PMF ℤ) : PMF (Column p) :=
  (PMF.pi fun i => (law (a i)).map fun z : ℤ => (z : ZMod p.q)).map pack

def perturb (seed : PMF (ZMod S.m)) (law : ℤ → PMF ℤ) : PMF (Column p) :=
  let _ := S.hm
  (PMF.pi fun _ : Fin S.d => seed).bind fun x => roundAll (S.transform x) law

def finitePerturb : PMF (Column p) :=
  perturb S (CDT.centered S.m S.seedStd S.seedCut S.bits)
    (fun a => CDT.roundDraw S.pos a S.f S.roundCut S.bits)

def untruncated : PMF (Column p) :=
  perturb S (noise S.m S.seedStd) (fun a => CDT.roundIdeal S.pos a S.f)

def seedError : ℝ := S.d * (CDT.quant S.seedCut S.bits + tail S.seedStd S.seedCut)

def roundingError : ℝ :=
  (p.mB * p.n : ℕ) * (CDT.quant S.roundCut S.bits + 6 * (1 / 4 : ℝ)^S.M)

omit [NeZero p.q] in
theorem seedError_nonneg : 0 ≤ seedError S :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg (CDT.quant_nonneg _ _) ENNReal.toReal_nonneg)

omit [NeZero p.q] in
theorem roundingError_nonneg : 0 ≤ roundingError S :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg (CDT.quant_nonneg _ _) (by positivity))

private theorem product_tv {ι α : Type} [Fintype ι] [DecidableEq ι] [Finite α]
    (a b : ι → PMF α) {δ : ℝ} (h : ∀ i, CloseTo (a i) (b i) (ENNReal.ofReal δ)) :
    CloseTo (PMF.pi a) (PMF.pi b) (ENNReal.ofReal (Fintype.card ι * δ)) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    closeTo_pi a b (fun _ => ENNReal.ofReal δ) h

theorem perturb_tv (hw : 1 ≤ S.width) (hc : S.width * Real.sqrt S.M ≤ S.roundCut) :
    CloseTo (finitePerturb S) (untruncated S)
      (ENNReal.ofReal (seedError S + roundingError S)) := by
  let _ := S.hm
  have hs := product_tv (fun _ : Fin S.d => CDT.centered S.m S.seedStd S.seedCut S.bits)
    (fun _ => noise S.m S.seedStd) (fun _ => CDT.centered_tv _ _ _ _)
  rw [Fintype.card_fin] at hs
  rw [ENNReal.ofReal_add (seedError_nonneg S) (roundingError_nonneg S)]
  refine hs.bind fun x _ => ?_
  let a := S.transform x
  have hr := product_tv
    (fun i => (CDT.roundDraw S.pos (a i) S.f S.roundCut S.bits).map fun z : ℤ => (z : ZMod p.q))
    (fun i => (CDT.roundIdeal S.pos (a i) S.f).map fun z : ℤ => (z : ZMod p.q))
    (fun i => (CDT.round_tv S.pos (a i) S.f S.roundCut S.bits S.M hw hc).map _)
  rw [show Fintype.card (Coordinate p) = p.mB * p.n by simp [Coordinate, Params.mB]] at hr
  exact hr.map pack

def gadgetBase : PMF (Digits p) :=
  PMF.pi fun _ => PMF.pi fun _ => noise p.q S.gadgetStd

def targetBase (p : Params) [NeZero p.q] : PMF (Column p) :=
  (PMF.pi fun _ : Coordinate p => noise p.q p.sigma).map pack

private theorem full_support {m : ℕ} {σ : ℚ} (h : 0 < σ) (x : ZMod m) :
    x ∈ (noise m σ).support := by
  have hs : 0 < Real.sqrt (2 * Real.pi) * σ := by positivity
  unfold noise
  dsimp only
  rw [dite_eq_left hs, PMF.mem_support_map_iff]
  refine ⟨x, ?_, rfl⟩
  refine (PMF.mem_support_map_iff (fun z : ℤ => (z : ZMod m)) (gaussZ _ hs) x).mpr ?_
  refine ⟨x.valMinAbs, ?_, ZMod.coe_valMinAbs x⟩
  rw [PMF.mem_support_iff, gaussZ_apply hs]
  exact (ENNReal.div_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).ne'

theorem gadget_nonempty (v : R p) : ∃ z ∈ gFiber v, z ∈ (gadgetBase S).support := by
  refine ⟨representative v, reconstruct_flat S.ok v, ?_⟩
  exact (PMF.mem_support_pi_iff _ _).mpr fun _ =>
    (PMF.mem_support_pi_iff _ _).mpr fun _ => full_support S.gadgetPos _

theorem target_support (h : p.AlgOK) (x : Column p) : x ∈ (targetBase p).support := by
  have hs : 0 < p.sigma := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp, _⟩ := h
    exact hp
  let w : Coordinate p → ZMod p.q := fun (j, k) => Sum.elim x.1 x.2 j k
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w,
    (PMF.mem_support_pi_iff _ _).mpr (fun _ => full_support hs _), rfl⟩

theorem target_nonempty (h : p.AlgOK) : ∃ x ∈ fiber I, x ∈ (targetBase p).support :=
  ⟨stack I.T (representative I.u), (row_stack I _).trans (reconstruct_flat h I.u),
    target_support h _⟩

def impl : PMF (Column p) := samplePre I S.ok (finitePerturb S) S.transcript

def ideal (h : p.AlgOK) : PMF (Column p) :=
  (targetBase p).filter (fiber I) (target_nonempty I h)

/-- The analytic modulus may include center discretization and transform
errors as a nonzero offset. -/
structure Budget where
  modulus : ℝ → ℝ
  monotone : Monotone modulus
  nonneg : ∀ r, 0 ≤ modulus r
  gadget : ℝ
  gadget_nonneg : 0 ≤ gadget
  smoothing : ℝ
  smoothing_nonneg : 0 ≤ smoothing

variable (B : Budget)

/-- Instantiate the gadget term of the transfer via finite GPV draws.
The remaining error η concerns Gaussian smoothing and center precision
in the untruncated conditional sampler. -/
theorem gadget_transfer (C : GPV.Config p) (hs : S.transcript = GPV.transcript C)
    {η : ℝ} (hη : 0 ≤ η) (hb : GPV.error C + η ≤ B.gadget)
    (href : ∀ v, CloseTo (sampleG S.ok (GPV.reference C) v)
      (idealG (gadgetBase S) (gadget_nonempty S) v) (ENNReal.ofReal η)) (v : R p) :
    CloseTo (sampleG S.ok S.transcript v)
      (idealG (gadgetBase S) (gadget_nonempty S) v) (ENNReal.ofReal B.gadget) := by
  rw [hs]
  apply CloseTo.mono _ (ENNReal.ofReal_le_ofReal hb)
  rw [ENNReal.ofReal_add (GPV.error_nonneg C) hη]
  exact (GPV.sampleG_tv C S.ok v).trans (href v)

/-- Explicit hypotheses for the statistical branch. The covariance residual
alone cannot bound TV of arbitrary laws. A stability estimate for the
particular transformed law, a GPV sampling estimate, and Gaussian mass
bounds are required. -/
structure Evidence : Prop where
  width : 1 ≤ S.width
  cutoff : S.width * Real.sqrt S.M ≤ S.roundCut
  stability : CloseTo (untruncated S) S.perturbation (ENNReal.ofReal (B.modulus S.residual))
  gadget : ∀ v, CloseTo (sampleG S.ok S.transcript v)
    (idealG (gadgetBase S) (gadget_nonempty S) v) (ENNReal.ofReal B.gadget)
  masses : ∃ K : ℝ≥0∞, (∀ v, (gadgetBase S).toOuterMeasure (gFiber v) ≤ K) ∧
    ∀ x ∈ fiber I, ENNReal.ofReal (1 - B.smoothing) *
      (targetBase p x * ((targetBase p).toOuterMeasure (fiber I))⁻¹) ≤
      convolution I.T S.perturbation (gadgetBase S) x * K⁻¹

def cost (ε : ℝ) : ℝ :=
  seedError S + roundingError S + B.modulus ε + B.gadget + B.smoothing

omit [NeZero p.q] in
theorem cost_nonneg (ε : ℝ) : 0 ≤ cost S B ε :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (seedError_nonneg S) (roundingError_nonneg S))
    (B.nonneg ε)) B.gadget_nonneg) B.smoothing_nonneg

theorem statistical_transfer (e : Evidence I S B) {ε : ℝ} (h : S.residual ≤ ε) :
    CloseTo (impl I S) (ideal I S.ok) (ENNReal.ofReal (cost S B ε)) := by
  have hp := (perturb_tv S e.width e.cutoff).trans
    (e.stability.mono (ENNReal.ofReal_le_ofReal (B.monotone h)))
  have h₁ := add_nonneg (seedError_nonneg S) (roundingError_nonneg S)
  have h₂ := add_nonneg h₁ (B.nonneg ε)
  have h₃ := add_nonneg h₂ B.gadget_nonneg
  obtain ⟨K, hk, hc⟩ := e.masses
  rw [cost, ENNReal.ofReal_add h₃ B.smoothing_nonneg, ENNReal.ofReal_add h₂ B.gadget_nonneg,
    ENNReal.ofReal_add h₁ (B.nonneg ε)]
  refine CloseTo.trans ?_ (ideal_tv I S.perturbation _ _ (gadget_nonempty S)
    (target_nonempty I S.ok) B.smoothing_nonneg hk hc)
  exact hp.bind fun y _ => (e.gadget (syndrome I y)).map (fun z => y + stack I.T z)

theorem failure_transfer (e : Evidence I S B) {ε : ℝ} (h : S.residual ≤ ε)
    (fail : Column p → Prop) :
    prob (impl I S) fail ≤ prob (ideal I S.ok) fail + cost S B ε :=
  failure_probability_le fail (cost_nonneg S B ε) (statistical_transfer I S B e h)

/-- The public row, trapdoor, target and perturbation sampler may all
depend on the adaptive state. The continuation can retain the sampled
column in the transcript. -/
theorem adaptive_transfer {α : Type} (choose : Bool → ℕ → α → Input p)
    (sampler : Bool → ℕ → α → Scheme p) (cont : Bool → ℕ → α → Column p → PMF α)
    (accept : α → Prop) (init : Bool → PMF α) (Q : ℕ)
    (e : ∀ b n a, Evidence (choose b n a) (sampler b n a) B)
    (ε : Bool → ℕ → α → ℝ) (h : ∀ b n a, (sampler b n a).residual ≤ ε b n a)
    {δ : Bool → ℝ} (hδ : ∀ b, 0 ≤ δ b)
    (budget : ∀ b n a, cost (sampler b n a) B (ε b n a) ≤ δ b) :
    |advantage (fun b => queries
      (fun n a => (impl (choose b n a) (sampler b n a)).bind (cont b n a)) (init b) Q) accept -
      advantage (fun b => queries
      (fun n a => (ideal (choose b n a) (sampler b n a).ok).bind (cont b n a)) (init b) Q) accept| ≤
      Q * (δ true + δ false) :=
  query_advantage_transfer accept init Q hδ
    (fun b n a => ((statistical_transfer _ _ B (e b n a) (h b n a)).mono
      (ENNReal.ofReal_le_ofReal (budget b n a))).bind_left (cont b n a))

end Numerical
end
end AdvancedEncryption.ExpLUT.Practical.PreimageSampling
