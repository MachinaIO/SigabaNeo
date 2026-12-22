import ExpLUT.FlowFactorABI

/-! Every permitted global address falls inside the factor arena and its actual row policy. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

open LachesisReplayLink

variable {s : FactorJob} {i a k n w w' : Nat} {m : Bytes}

def FactorJob.contains (s : FactorJob) (a width : Nat) :=
  s.base ≤ a ∧ a+width ≤ s.base+fstatus s.wide+16

theorem factor_owned {L : s.Layout} {hi : i < 16} {width : Nat}
    (own : (s.Lane L i hi).own a width) :
    s.contains a width ∧ ∀ x, a ≤ x → x < a+width → Dense.ownsByte s.out 16 i x := by
  simp only [FactorJob.Lane,Factor.own,inside] at own
  constructor
  · cases u : s.wide <;>
      simp [FactorJob.contains,u,ftraps,flower,fstatus,frect,fsquare] at * <;> omega
  · intro x lo ub
    simp [Dense.ownsByte,FactorJob.out,factorOut,denseArray,hi]
    omega

theorem factor_readable {L : s.Layout} {hi : i < 16} {width : Nat}
    (read : (s.Lane L i hi).input a width ∨ (s.Lane L i hi).own a width) :
    s.contains a width ∧ ∀ x, a ≤ x → x < a+width → Dense.readsByte s.out 16 i x := by
  rcases read with input|own
  · simp only [FactorJob.Lane,Factor.input] at input
    constructor
    · cases u : s.wide <;> simp [FactorJob.contains,u,ftraps,fscale,fstatus] at * <;> omega
    · intro x lo ub
      apply Bool.and_eq_true_iff.mpr
      refine ⟨decide_eq_true hi, Bool.or_eq_true_iff.mpr (Or.inr ?_)⟩
      apply List.all_eq_true.mpr
      intro arr hm
      simp only [FactorJob.out,factorOut,List.mem_cons,List.not_mem_nil,or_false] at hm
      apply decide_eq_true
      rcases hm with rfl|rfl|rfl <;> cases u : s.wide <;>
        simp [denseArray,PEArray.limit,u,ftraps,flower,fstatus,frect,fsquare,fscale] at * <;> omega
  · obtain ⟨r,h⟩ := factor_owned own
    exact ⟨r,fun x lo ub => by simp [Dense.readsByte,hi,h x lo ub]⟩

theorem FactorJob.contains.covers (b : s.contains a k) (l : s.Layout) :
    CoveredBytes s.heap a k := by
  intro j hj
  obtain ⟨lo,ub⟩ := b
  rw [show a+j = s.base + (a+j-s.base) by omega]
  exact l.mapped _ (by omega)

theorem FactorJob.contains.resident (b : s.contains a k) (ok : s.Memory m)
    (j : Nat) (hj : j < k) : available s.init m (cell s.heap (a+j)) := by
  obtain ⟨lo,ub⟩ := b
  rw [show a+j = s.base + (a+j-s.base) by omega]
  exact ok.global _ (by omega)

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_owned
#print axioms Flow.factor_readable
#print axioms Flow.FactorJob.contains.covers
#print axioms Flow.FactorJob.contains.resident
end ExpLUT
