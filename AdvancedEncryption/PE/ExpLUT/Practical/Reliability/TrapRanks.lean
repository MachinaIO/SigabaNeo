import PE.ExpLUT.Practical.Reliability.TrapEnvelope

/-! The inverse CDF of the actual trapdoor table. Each interval of first
word ranks is bounded by the symmetric count for its output. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace TrapLaw
open BlockSampler.IntegerTable

def sigma : IntegerTable.Parameters := ⟨0,84449194369442332672,factors⟩

theorem sigma_eq : normal trapdoorStdDev = sigma := by
  have h : ⌊trapdoorStdDev * (unit : ℚ)⌋₊ = 84449194369442332672 := by
    apply (Nat.floor_eq_iff (by norm_num [trapdoorStdDev,unit])).mpr
    norm_num [trapdoorStdDev,unit]
  rw [normal,h]
  rfl

theorem valid : Valid sigma := validTable _ rfl (by decide +kernel)
abbrev blocks := (table sigma valid).bins
theorem half_eq : half sigma = 60 := by decide +kernel
theorem step_eq : blocks.shift = 0 := by decide +kernel

def running (n : ℕ) := Extension.accum (fun i => bin sigma i) n

theorem sums (n : ℕ) (h : n ≤ 121) : blocks.weights.cumulative n = running n := by
  induction n with
  | zero =>
    refine Finset.sum_eq_zero fun i hi => ite_eq_right ?_
    have := (Finset.mem_Icc.mp hi).1
    omega
  | succ n ih =>
    rw [Nat.cast_succ, CDT.Weights.cumulative_succ, ih (by omega)]
    · rfl
    change (n : ℤ) ∈ Finset.Icc ((half sigma:ℤ) - half sigma) ((half sigma:ℤ) + half sigma)
    rw [half_eq, Finset.mem_Icc]
    omega

def total := 211682738376253236513
def cutoff (x : ℕ) := (x*2^64 + (total-1))/total
def point (i : ℕ) := if i % 2 = 0 then 60 - i/2 else 61 + i/2
def index (j : ℕ) := if j ≤ 60 then 2*(60-j) else 2*(j-61)+1

theorem index_point {i : ℕ} (h : i < 121) : index (point i) = i := by
  unfold index point
  split_ifs <;> omega

theorem point_index {j : ℕ} (h : j < 121) : point (index j) = j := by
  unfold point index
  split_ifs <;> omega

theorem point_lt {i : ℕ} (h : i < 121) : point i < 121 := by unfold point; split <;> omega
theorem index_lt {i : ℕ} (h : i < 121) : index i < 121 := by unfold index; split <;> omega

/-- A running sum certifies all changes of the inverse CDF and its final
normalization without evaluating 121 separate prefixes of the table. -/
def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, w => decide (w = total)
  | n+1, i, w =>
    let next := w + bin sigma i
    decide (cutoff next ≤ cutoff w + cap (point i)) && scan n (i+1) next

theorem certificate : scan 121 0 0 = true := by decide +kernel

theorem scan_sound {n i : ℕ} (h : scan n i (running i) = true) :
    running (i+n) = total ∧
    ∀ j, i ≤ j → j < i+n →
      cutoff (running (j+1)) ≤ cutoff (running j) + cap (point j) := by
  induction n generalizing i with
  | zero =>
    rw [scan, decide_eq_true_eq] at h
    exact ⟨h, fun j _ _ => by omega⟩
  | succ n ih =>
    rw [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    have h' := ih (i := i+1) h.2
    rw [show i+n.succ = i+1+n by omega]
    refine ⟨h'.1,fun j hj hk => ?_⟩
    by_cases hi : i = j
    · subst j
      exact h.1
    exact h'.2 j (by omega) hk

theorem totals : blocks.weights.total = total := by
  have he : running 121 = total := (scan_sound (i := 0) (n := 121) certificate).1
  rw [← he, ← sums 121 le_rfl]
  apply Finset.sum_congr rfl
  intro z hz
  have bound := (Finset.mem_Icc.mp hz).2
  change z ≤ (half sigma:ℤ) + half sigma at bound
  rw [half_eq] at bound
  exact (ite_eq_left (show z < ((121:ℕ) : ℤ) by omega)).symm

theorem cutoff_le (i : ℕ) (hi : i ≤ 121) : cutoff (running i) ≤ 2^64 := by
  have ht : running i ≤ total := by
    rw [← totals, ← sums i hi]
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · exact le_rfl
    · exact Nat.zero_le _
  rw [cutoff, Nat.div_le_iff_le_mul (by decide : 0 < total)]
  unfold total at *
  omega

theorem cutoff_iff (a x : ℕ) : a*total/2^64 < x ↔ a < cutoff x := by
  rw [cutoff, Nat.div_lt_iff_lt_mul (by decide), Nat.lt_div_iff_mul_lt (by decide : 0 < total),
    Nat.add_sub_cancel]

def located (w : Tape) := blocks.weights.findBin 64 (headCoins w).1
def pos (w : Tape) := (located w).toNat

theorem position (w : Tape) : (pos w : ℤ) = located w :=
  Int.toNat_of_nonneg (bin_rank blocks _ 0).1

theorem below (i : ℕ) (hi : i ≤ 121) (w : Tape) :
    pos w < i ↔ (headCoins w).1.val < cutoff (running i) := by
  rw [← Int.ofNat_lt, position, located, (bin_rank _ _ _).2, totals, sums _ hi, cutoff_iff]

theorem pos_lt (w : Tape) : pos w < 121 := by
  rw [below 121 le_rfl, (show running 121 = total from
    (scan_sound (i := 0) (n := 121) certificate).1), show cutoff total = 2^64 by decide]
  exact (headCoins w).1.isLt

def tag (w : Tape) : Fin 121 := ⟨point (pos w), point_lt (pos_lt w)⟩

theorem signed (w : Tape) :
    CDT.Block.point blocks (located w) 0 = ((tag w).val : ℤ) - 60 := by
  rw [CDT.Block.point, step_eq, show blocks.base = 0 by decide +kernel, ← position]
  simp only [pow_zero, Nat.cast_one, mul_one, Nat.cast_zero, add_zero, zero_add, tag, point]
  have := pos_lt w
  split_ifs <;> omega

theorem trap_read (w : Tape) (a : ℕ) :
    gaussian (normal trapdoorStdDev) w a = some (((tag (slot w a db)).val:ℤ)-60) := by
  rw [sigma_eq, gaussian, dite_eq_left valid, sample_first _ step_eq]
  exact congrArg some (signed _)

#print axioms certificate
#print axioms trap_read
end TrapLaw
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
