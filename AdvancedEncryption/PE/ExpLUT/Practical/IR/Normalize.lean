import PE.ExpLUT.Practical.IR.Scan

/-! Physical column division through the scalar loop, including the first error and every unaffected lower entry. -/
namespace ExpLUT.LDL

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

set_option linter.unusedSimpArgs true

def quotient (z : C) (d : Q) : C :=
  ⟨computeQ .divide z.re d,computeQ .divide z.im d⟩

def divided (x : Square) (k r : Nat) := quotient (x r k) (x k k).re

/-- A whole column is computed before its first use in the trailing block. -/
def normalized (x : Square) (k cut : Nat) : Square := fun r t =>
  if t = k ∧ k < r ∧ r < cut then divided x k r else x r t

def divideSweep (n k : Nat) (d : Q) (a : Matrix) :=
  traverse (fun i m => write m (i*n+k) (quotient (m (i*n+k)) d))
    (n-(k+1)) (k+1) ⟨a,true⟩

def DivOK (n k : Nat) (x : Square) := ∀ r, k < r → r < n → (divided x k r).valid

variable {a : Matrix} {n i j k : Nat} {x : Square}

theorem divide_sweep (hk : k < n) (h : Stores n a x) :
    Reaches (DivOK n k x) (fun u => Stores n u (normalized x k n))
      (divideSweep n k (x k k).re a) := by
  unfold divideSweep
  refine (scan_from _ (fun r => (divided x k r).valid = true)
    (fun i u => Stores n u (normalized x k i)) n (k+1) hk _ ?_ ?_).weaken
    ⟨And.right,fun ok => ⟨rfl,ok⟩⟩ (fun _ => id)
  · intro _ r hr t ht
    dsimp only
    rw [h r hr t ht,normalized,ite_eq_right (by omega)]
  · intro i lo hi m prev
    have cell : m (i*n+k) = x i k := by
      rw [prev i hi k (by omega),normalized,ite_eq_right (by omega)]
    rw [cell]
    refine ⟨Iff.rfl,?_⟩
    intro _ r hr t ht
    change put m (i*n+k) (divided x k i) (r*n+t) = _
    rw [get_put _ _ hk (by omega),prev r hr t ht]
    simp only [normalized]
    split
    next eq =>
      obtain ⟨rfl,rfl⟩ := eq
      rw [ite_eq_left (by omega)]
    next ne => simp only [show (t=k ∧ k<r ∧ r<i+1) ↔ t=k ∧ k<r ∧ r<i by omega]

end ExpLUT.LDL
