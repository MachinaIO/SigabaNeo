import PE.ExpLUT.Practical.Reliability.CalendarPair

/-! The physical table stores exactly the positive prefix through the last real bin, omitting a trailing sentinel. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Lookup
open IntegerTable

variable (A : Parameters)

def count := 2*half A
theorem capacity : 0 < count A ∧ count A ≤ 192 := by
  unfold count half
  generalize A.sigma / unit = t
  split_ifs <;> constructor <;> omega

def scan : ℕ → Pair
  | 0 => ⟨0,0⟩
  | i+1 => (scan i).add ⟨0,UInt64.ofNat (bin A i)⟩

theorem bin_lt (i : ℤ) : bin A i < 2^64 := by
  unfold bin
  dsimp only
  split
  · decide
  exact weight_bound A _

variable (v : Valid A)
abbrev weights := (table A v).bins.weights

theorem cumulative_zero : (weights A v).cumulative 0 = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have := (Finset.mem_Icc.mp hi).1
  split <;> omega

theorem step (i : ℕ) (h : i ≤ count A) :
    (weights A v).cumulative ((i:ℤ)+1) = (weights A v).cumulative i + bin A i := by
  apply CDT.Weights.cumulative_succ
  rw [Finset.mem_Icc]
  change (half A:ℤ) - half A ≤ i ∧ (i:ℤ) ≤ half A + (half A:ℤ)
  unfold count at h
  omega

theorem exact_prefix (n : ℕ) (h : n ≤ count A) :
    (scan A n).value = (weights A v).cumulative n ∧ (scan A n).value ≤ n*2^64 := by
  induction n with
  | zero => simp [scan,Pair.value,cumulative_zero]
  | succ i ih =>
    obtain ⟨he,hb⟩ := ih (by omega)
    let z : Pair := ⟨0,UInt64.ofNat (bin A i)⟩
    have hx : z.value = bin A i := by
      change 0*2^64 + bin A i % 2^64 = bin A i
      rw [Nat.mod_eq_of_lt (bin_lt A i),zero_mul,zero_add]
    have hz := bin_lt A i
    have := capacity A
    rw [scan, Pair.add_eq _ z (by omega),hx,Nat.cast_succ,step A v _ (by omega)]
    constructor <;> omega

theorem last : (weights A v).cumulative (count A) = (weights A v).total := by
  have h := step A v (count A) le_rfl
  have z : bin A (count A) = 0 := by simp [bin,count]
  rw [z,Nat.add_zero] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i hi
  have hb := (Finset.mem_Icc.mp hi).2
  change i ≤ (half A:ℤ) + half A at hb
  unfold count
  split <;> omega

theorem total : (scan A (count A)).value = (weights A v).total :=
  (exact_prefix A v _ le_rfl).1.trans (last A v)

include v in
theorem nonempty : 0 < (scan A (count A)).value := by
  rw [total A v]
  exact v

def envelope (k : ℕ) : UInt64 :=
  (scan A (k+1)).lo - if k = 0 then 0 else (scan A k).lo

include v in
theorem envelope_eq {k : ℕ} (h : k < count A) :
    (envelope A k).toNat = bin A k := by
  have h0 : (if k = 0 then (0:UInt64) else (scan A k).lo) = (scan A k).lo := by
    split
    · subst k; rfl
    rfl
  rw [envelope,h0]
  apply Pair.lo_gap _ _ _ (bin_lt A k)
  rw [(exact_prefix A v _ h).1,(exact_prefix A v _ h.le).1,Nat.cast_succ,step A v _ h.le]

#print axioms total
#print axioms envelope_eq
end Lookup

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
