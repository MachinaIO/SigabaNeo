import PE.ExpLUT.Practical.Reliability.CalendarPrefix

/-! The bounded UInt64 binary search succeeds on the physical table, including zero-weight bins. -/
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

def middle (a b : ℕ) := ((UInt64.ofNat a + UInt64.ofNat b)/2).toNat
theorem middle_eq (a b : ℕ) (ha : a ≤ 192) (hb : b ≤ 192) :
    middle a b = (a+b)/2 := by
  rw [middle,UInt64.toNat_div,UInt64.toNat_add]
  change (a % 2^64 + b % 2^64) % 2^64 / 2 = _
  omega

variable (A : Parameters)

/-- Failure is observable if the iteration bound runs out or any
physical cumulative entry would be read out of range. -/
def loop (len : ℕ) (sums : ℕ → Pair) (r : Pair) : ℕ → ℕ → ℕ → Option ℕ
  | 0, a, b => if a < b then none else some a
  | n+1, a, b =>
      if a < b then
        let m := middle a b
        if m < len then
          if r.less (sums (m+1)) then loop len sums r n a m else loop len sums r n (m+1) b
        else none
      else some a

def lookup (u : UInt64) :=
  loop (count A) (scan A) ((scan A (count A)).rank u) 8 0 (count A)

abbrev word (x : UInt64) : Extension.Word := ⟨x.toNat,x.toNat_lt⟩

variable (v : Valid A)

theorem cut (u : UInt64) :
    let j := (weights A v).findBin 64 (word u)
    let r := ((scan A (count A)).rank u).value
    0 ≤ j ∧ j < (count A:ℤ) ∧
      (weights A v).cumulative j ≤ r ∧ r < (weights A v).cumulative (j+1) := by
  let w := weights A v
  let t := w.ranked 64
  let j := t.lookup (word u)
  have hit : j ∈ t.hits (word u) := Finset.min'_mem _ _
  have hj := (Finset.mem_filter.mp hit).1
  have hb := (w.lookup_rank 64 (word u) j hj).mp rfl
  obtain ⟨hx,hy⟩ := Finset.mem_Icc.mp hj
  change (half A:ℤ) - half A ≤ j at hx
  change j ≤ (half A:ℤ) + half A at hy
  dsimp only
  rw [(weights A v).findBin_eq 64 (word u), Pair.rank_eq, total A v]
  change 0 ≤ j ∧ j < (count A:ℤ) ∧ _
  refine ⟨by omega, ?_, hb⟩
  have he : j ≤ (count A:ℤ) := by unfold count; omega
  refine lt_of_le_of_ne he ?_
  intro hh
  have hz : w.w j = 0 := by
    change bin A j = 0
    rw [hh]
    simp [bin,count]
  have hf := hb.2
  rw [w.cumulative_succ j (Finset.mem_filter.mp hit).1, hz, Nat.add_zero] at hf
  exact (not_lt.mpr hb.1) hf

theorem search (u : UInt64) :
    let j := (weights A v).findBin 64 (word u)
    lookup A u = some j.toNat ∧ 0 ≤ j ∧ j.toNat < count A := by
  let w := weights A v
  let r := (scan A (count A)).rank u
  let j := w.findBin 64 (word u)
  obtain ⟨hx,hy,hl,hr⟩ := cut A v u
  change 0 ≤ j at hx
  change j < (count A:ℤ) at hy
  have hmono : Monotone w.cumulative := by
    intro a b h
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> omega
  have hw := capacity A
  have go (n a b : ℕ) (hab : a ≤ j) (hjb : j ≤ b) (hc : b ≤ count A)
      (hn : b - a < 2^n) : loop (count A) (scan A) r n a b = some j.toNat := by
    induction n generalizing a b with
    | zero =>
      rw [loop]
      split <;> first | omega | congr 1; omega
    | succ n ih =>
      rw [pow_succ] at hn
      rw [loop]
      split
      · rename_i ha
        dsimp only
        rw [middle_eq a b (by omega) (by omega)]
        have hm : (a+b)/2 < count A := by omega
        simp only [hm,ite_true,Pair.less_iff,(exact_prefix A v _ hm).1,Nat.cast_succ]
        split
        · rename_i hlt
          have : j < (↑((a+b)/2:ℕ):ℤ) + 1 :=
            lt_of_not_ge (fun h => (not_lt.mpr ((hmono h).trans hl)) hlt)
          apply ih <;> omega
        · rename_i hge
          have : (↑((a+b)/2:ℕ):ℤ) + 1 < j + 1 :=
            lt_of_not_ge (fun h => hge (hr.trans_le (hmono h)))
          apply ih <;> omega
      · congr 1; omega
  change lookup A u = some j.toNat ∧ 0 ≤ j ∧ j.toNat < count A
  exact ⟨go 8 0 (count A) (by simpa using hx) hy.le le_rfl (by omega),hx,by omega⟩

#print axioms search
end Lookup

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
