import SigabaNeoStd.Circuit.Direct.Arrays

/-! Population count and reduction of an arbitrary input width to a
Mersenne residue. The count uses exactly log2(n)+1 bits before reduction. -/
namespace SigabaNeo.Circuit.Direct.Mersenne
open Block
set_option autoImplicit false

variable {n u b k : Nat} {x : Bus}

theorem popcount_at (n w : Nat) (x : Bus) :
    Holds ((popcount w n).run x) 0 w (Finset.univ.filter fun i : Fin n => x i).card := by
  have e : (Finset.univ.filter fun i : Fin n => x i).card =
      ∑ j ∈ Finset.range n, (x j).toNat := by
    rw [Finset.card_filter,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    cases h : x i <;> rfl
  rw [e]
  apply fold_invariant n w (constant 0) (fun i => append 1 (pins i) (literal 0)) (add w) x
    (fun t y => Holds y 0 w (∑ j ∈ Finset.range t, (x j).toNat))
  · simp [Holds,constant_run]
  intro j hj y hy i hi
  rw [Nat.zero_add,Finset.sum_range_succ]
  apply add_low _ _ _ _ _ i hi
  · intro z hz
    rw [append_left hz]
    simpa using hy z hz
  · intro z hz
    rw [append_right,Nat.testBit_bool_toNat]
    cases z <;> simp [append,pins,literal,Pin.read]

theorem reduce_at (hu : u < 2^b) (h : Holds x 0 b u) :
    At ((rem b k).run (append b x (fun _ => true))) 0 (u : Z k) := by
  intro i hi
  rw [Nat.zero_add,ZMod.val_natCast]
  apply rem_exact _ hu (width k) (pos (Nat.zero_lt_of_lt hi)) _ _ i hi
  · intro j hj
    rw [append_left hj]
    simpa using h j hj
  · intro j hj
    rw [append_right,ones hj]

def count (n k : Nat) :=
  let w := n.log2+1
  seq (pair w (popcount w n) (wires fun _ => .lit true)) (rem w k)

theorem count_at (n k : Nat) (x : Bus) :
    At ((count n k).run x) 0 ((Finset.univ.filter fun i : Fin n => x i).card : Z k) := by
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => x i = true)
  simp only [Finset.card_univ,Fintype.card_fin] at h
  exact reduce_at (h.trans_lt Nat.lt_log2_self) (popcount_at n (n.log2+1) x)

end SigabaNeo.Circuit.Direct.Mersenne
