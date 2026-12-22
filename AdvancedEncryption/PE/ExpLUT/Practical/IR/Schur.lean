import PE.ExpLUT.Practical.IR.Normalize

/-! The physical Schur row reads the normalized column while in-place writes change each lower entry once. -/
namespace ExpLUT.LDL

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

set_option linter.unusedSimpArgs true

def rank (x : Square) (k i j : Nat) :=
  correction (x i j) (times (divided x k i) (x k k).re) (divided x k j)

/-- The frontier is the first row and column not yet updated. -/
def partialBlock (x : Square) (n k row col : Nat) : Square := fun r t =>
  if k < t ∧ (r < row ∨ r = row ∧ t < col) then
    let z := rank x k r t
    if r = t then diagonal z else z
  else normalized x k n r t

def changeRow (n k : Nat) (d : Q) (i : Nat) (m : Matrix) :=
  let v := times (m (i*n+k)) d
  traverse (fun j u => update n i j u (correction (u (i*n+j)) v (u (j*n+k))))
    (i-k) (k+1) ⟨m,true⟩

variable {a : Matrix} {n i j k : Nat} {x : Square}

theorem block_column {r t w : Nat} (hr : k < r) (hi : r < n)
    (prev : Stores n a (partialBlock x n k t w)) :
    a (r*n+k) = divided x k r := by
  rw [prev r hi k (by omega),partialBlock,ite_eq_right (by omega),normalized,
    ite_eq_left (by omega)]

theorem change_row (lo : k < i) (hi : i < n)
    (prev : Stores n a (partialBlock x n k i (k+1))) :
    Reaches (∀ j, k < j → j ≤ i → (rank x k i j).valid)
      (fun u => Stores n u (partialBlock x n k (i+1) (k+1)))
      (changeRow n k (x k k).re i a) := by
  unfold changeRow
  rw [block_column lo hi prev]
  dsimp only
  rw [show i-k = (i+1)-(k+1) by omega]
  refine (scan_from _ (fun j => (rank x k i j).valid = true)
    (fun cut m => Stores n m (partialBlock x n k i cut)) (i+1) (k+1) (by omega)
    _ (fun _ => prev) ?_).weaken ?_ ?_
  · intro j lj hj m stage
    have cur : m (i*n+j) = x i j := by
      rw [stage i hi j (by omega),partialBlock,ite_eq_right (by omega),normalized,
        ite_eq_right (by omega)]
    rw [cur,block_column (r:=j) lj (by omega) stage]
    change Reaches _ _ (update n i j m (rank x k i j))
    rw [show (rank x k i j).valid = (update n i j m (rank x k i j)).ok from
      (update_ok ..).symm]
    refine ⟨Iff.rfl,?_⟩
    intro valid r hr t ht
    rw [update_ok] at valid
    rw [update_lower hi (by omega) hr ht m _ valid,stage r hr t ht]
    simp only [partialBlock]
    split
    next eq =>
      obtain ⟨rfl,rfl⟩ := eq
      exact (ite_eq_left (by omega)).symm
    next ne =>
      simp only [show (k<t ∧ (r<i ∨ r=i ∧ t<j+1)) ↔ k<t ∧ (r<i ∨ r=i ∧ t<j) by omega]
  · exact ⟨fun h j lj hj => h.2 j lj (by omega),
      fun h => ⟨rfl,fun j lj hj => h j lj (by omega)⟩⟩
  · intro m stage r hr t ht
    rw [stage r hr t ht]
    simp only [partialBlock]
    simp only [show (k<t ∧ (r<i ∨ r=i ∧ t<i+1)) ↔ k<t ∧ (r<i+1 ∨ r=i+1 ∧ t<k+1) by omega]

end ExpLUT.LDL
