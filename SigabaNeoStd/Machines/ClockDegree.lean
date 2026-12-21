import SigabaNeoStd.Machines.Prog.LeadingDegree
import SigabaNeo.Trusted.TightCost

/-! # From a clock and a state count to a tight cost, including oracle charges -/

namespace SigabaNeo

namespace LeadingDegree

theorem const (a : ℕ) : LeadingDegree (fun _ ↦ a) 0 := of_polyCost (.const _)
theorem index : LeadingDegree (fun n ↦ n) 1 := of_polyCost .index

theorem pow {f : ℕ → ℕ} {d : ℕ} (hf : LeadingDegree f d) (k : ℕ) :
    LeadingDegree (fun n ↦ (f n)^k) (d*k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [Nat.mul_succ, pow_succ] using ih.mul hf

theorem add_one_size : LeadingDegree (fun n ↦ Nat.size (n+1)) 0 := by
  apply (size.add (const 1)).mono
  intro n
  apply Nat.size_le.mpr
  rw [pow_succ]
  have := Nat.lt_size_self n
  omega

theorem natSize {f : ℕ → ℕ} {d : ℕ} (hf : LeadingDegree f d) :
    LeadingDegree (fun n ↦ Nat.size (f n)) d :=
  hf.mono fun _ ↦ Nat.size_le.mpr Nat.lt_two_pow_self

/-- Infer a degree from sums, products and powers, using local bounds as leaves. -/
scoped syntax "leading_degree" : tactic
macro_rules
  | `(tactic| leading_degree) =>
    `(tactic| with_reducible first
      | assumption
      | exact LeadingDegree.index
      | exact LeadingDegree.const _
      | exact LeadingDegree.add_one_size
      | exact LeadingDegree.size
      | apply LeadingDegree.add <;> leading_degree
      | apply LeadingDegree.mul <;> leading_degree
      | apply LeadingDegree.pow <;> leading_degree
      | apply LeadingDegree.max <;> leading_degree
      | apply LeadingDegree.natSize <;> leading_degree)

end LeadingDegree

open Filter
open scoped LeadingDegree

/-- A time lower bound suffices when the clock dominates the table and the
worst-case query charges in leading degree. The number of tapes is fixed. -/
theorem Machine.tightCost_of_clock {k ops d a : ℕ} (M : ℕ → Machine ops)
    (c : ℕ → Fin ops × List Bool → ℕ)
    (hd : 0 < d) (ha : a+a ≤ d)
    (tapes : ∀ n, (M n).tapes = k)
    (states : LeadingDegree (fun n ↦ (M n).states) a)
    (time : LeadingDegree (fun n ↦ (M n).time) d)
    (queries : LeadingDegree (fun n ↦ (M n).oracleCost (c n)) d)
    (lower : ∀ n, n^d ≤ (M n).time) :
    TightCost (fun n ↦ (M n).costWith (c n)) (.polynomial d (by exact_mod_cast hd)) := by
  have table : LeadingDegree (fun n ↦ (M n).descLen) d := by
    simp only [descLen, tapes, entryBits]
    have hE := (LeadingDegree.const (4+4*k+4*ops+Nat.size ops)).add states.natSize
    have ht := ((((LeadingDegree.const 6).mul states).mul (.const (3^k))).mul
      (.const (3^ops))).mul hE
    exact ht.weaken (by simpa using ha)
  have upper : LeadingDegree (fun n ↦ (M n).costWith (c n)) d := by
    simpa [costWith, cost] using (time.add table).add queries
  refine TightCost.of_polynomial _ (upper.costLe hd) 1 ?_
  filter_upwards with n
  rw [one_mul, Rat.cast_natCast, Real.rpow_natCast]
  have h : n^d ≤ (M n).costWith (c n) :=
    (lower n).trans ((Nat.le_add_right (M n).time (M n).descLen).trans ((M n).cost_le_costWith _))
  exact_mod_cast h

end SigabaNeo
