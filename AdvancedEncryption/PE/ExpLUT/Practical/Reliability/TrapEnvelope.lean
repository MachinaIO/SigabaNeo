import PE.ExpLUT.Practical.Reliability.Rates
import PE.ExpLUT.Practical.AdmissionRisk.Interface

/-! A symmetric reference law for the trapdoor input only. Its support,
normalization and all 201 required even moments are certified using integer
rank counts. No floating-point or native decision procedure is used. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace TrapLaw

/-- Each entry is the larger of the two rank counts at a given absolute
value. The comparison to the generated table is proved in TrapRanks. -/
def envelope : List ℕ := [
  1607511172290804280, 1569614400696186097, 1461200789931503800, 1296894866688665915,
  1097431933603312765, 885377262543144352, 681015638700997030, 499417498132474093,
  349179206311917231, 232761389682169626, 147928365479875698, 89633411221460991,
  51780511999144502, 28519421051085192, 14975903013694287, 7497617521500370,
  3578751095782772, 1628612093349866, 706613232177847, 292296641646207,
  115277310199377, 43345277973257, 15538807968454, 5310941968441,
  1730626547957, 537666671113, 159257839640, 44974513400,
  12109050083, 3108362257, 760731023, 177504177,
  39487894, 8375242, 1693591, 326511,
  60016, 10518, 1757, 280,
  43, 6, 1, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0]

def distance (i : ℕ) := ((i:ℤ)-60).natAbs

def cap (i : ℕ) := envelope[distance i]?.getD 0

def denom := 2^64 + 22

theorem accum_eq (f : ℕ → ℕ) (n : ℕ) :
    ∑ i : Fin n, f i.val = Extension.accum f n := by
  induction n with
  | zero => simp [Extension.accum]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, f i.val) + f n = _
    rw [ih, Extension.accum]

theorem cap_sum : (∑ i : Fin 121, cap i.val) = denom := by
  rw [accum_eq]
  decide +kernel

theorem cap_symm (i : Fin 121) : cap i.rev.val = cap i.val := by
  have hd : distance i.rev.val = distance i.val := by
    rw [Fin.val_rev]
    unfold distance
    omega
  unfold cap
  rw [hd]

theorem normalize :
    ∑ i : Fin 121, (cap i.val : ℝ≥0∞) / (denom : ℝ≥0∞) = 1 := by
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, cap_sum, ← div_eq_mul_inv]
  exact ENNReal.div_self (by norm_num [denom]) (ENNReal.natCast_ne_top _)

/-- Symmetric law dominating the real CDT after multiplying by (U+22)/U. -/
def symmetric : PMF (Fin 121) :=
  PMF.ofFintype (fun i => (cap i.val : ℝ≥0∞) / (denom : ℝ≥0∞)) normalize

theorem symm_apply (i : Fin 121) : symmetric i = (cap i.val : ℝ≥0∞) / (denom : ℝ≥0∞) :=
  PMF.ofFintype_apply _ _

theorem symm_rev (i : Fin 121) : symmetric i.rev = symmetric i := by
  rw [symm_apply, symm_apply, cap_symm]

def powerMass (k : ℕ) :=
  Extension.accum (fun i => cap i * distance i ^ (2*k)) 121

def checkMoment (k : ℕ) := decide
  (powerMass k * (2^k * k.factorial) * 50^(2*k) ≤
    denom * (2*k).factorial * 229^(2*k))

def checkThrough (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && checkThrough f n

theorem from_prefix {f : ℕ → Bool} {n k : ℕ} (h : checkThrough f n = true) (hk : k < n) :
    f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkThrough, Bool.and_eq_true] at h
    by_cases h' : k = n
    · exact h'.symm ▸ h.1
    exact ih h.2 (by omega)

set_option maxRecDepth 60000 in
theorem all_moments : checkThrough checkMoment 201 = true := by decide +kernel

theorem moment_sum (k : ℕ) :
    ∑ i : Fin 121, (symmetric i).toReal * ((i.val : ℝ)-60)^(2*k) =
      (powerMass k : ℝ) / (denom : ℝ) := by
  rw [powerMass, ← accum_eq, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (distance i.val : ℝ) = |(i.val : ℝ)-60| := by
    rw [distance, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    push_cast
    rfl
  rw [symm_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Nat.cast_mul, Nat.cast_pow, h, (even_two_mul k).pow_abs, div_mul_eq_mul_div]

theorem moment_bound (k : ℕ) (hk : k ≤ 200) :
    ∑ i : Fin 121, (symmetric i).toReal * ((i.val : ℝ)-60)^(2*k) ≤
      ((Nat.factorial (2*k) : ℝ) / (2^k * (Nat.factorial k : ℝ))) * (4.58 : ℝ)^(2*k) := by
  rw [moment_sum]
  have h := of_decide_eq_true (show checkMoment k = true from
    from_prefix all_moments (by omega))
  have hr : (powerMass k : ℝ) * (2^k * (k.factorial : ℝ)) * 50^(2*k) ≤
      (denom : ℝ) * ((2*k).factorial : ℝ) * 229^(2*k) := by exact_mod_cast h
  have hp : (0:ℝ) < denom := by norm_num [denom]
  rw [show (4.58:ℝ) = 229/50 by norm_num, div_pow, div_mul_div_comm,
    div_le_div_iff₀ hp (by positivity), ← mul_assoc]
  exact hr.trans_eq (by ring)

theorem marginal : AdmissionRisk.Marginal symmetric := ⟨symm_rev,moment_bound⟩

#print axioms marginal
end TrapLaw
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
