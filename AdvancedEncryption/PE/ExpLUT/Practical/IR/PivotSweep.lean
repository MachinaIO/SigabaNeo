import PE.ExpLUT.Practical.IR.Schur

/-! Link the complete imperative pivot sweep to independently defined column and trailing-block values. -/
namespace ExpLUT.LDL

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

set_option linter.unusedSimpArgs true

def afterPivot (x : Square) (k : Nat) : Square := fun r t =>
  if k < r ∧ t = k then divided x k r
  else if k < t then
    let z := rank x k r t
    if r = t then diagonal z else z
  else x r t

structure PivotOK (n k : Nat) (x : Square) : Prop where
  positive : (x k k).re.positive
  divisions : DivOK n k x
  trailing : ∀ i, k < i → i < n → ∀ j, k < j → j ≤ i → (rank x k i j).valid

variable {a : Matrix} {n i j k : Nat} {x : Square}

theorem pivot_sweep (hk : k < n) (h : Stores n a x) :
    Reaches (PivotOK n k x) (fun m => Stores n m (afterPivot x k)) (columnSpec n k a) := by
  unfold columnSpec
  dsimp only
  rw [h k hk k (Nat.le_refl _)]
  split
  next pos =>
    have div := divide_sweep hk h
    have rows := scan_from (changeRow n k (x k k).re)
      (fun i => ∀ j, k < j → j ≤ i → (rank x k i j).valid)
      (fun i u => Stores n u (partialBlock x n k i (k+1))) n (k+1) hk
      (divideSweep n k (x k k).re a) (by
        intro ok r hr t ht
        rw [div.result ok r hr t ht,partialBlock,ite_eq_right (by omega)])
      (fun i lo hi _ state => change_row lo hi state)
    refine rows.weaken ?_ ?_
    · rw [div.status]
      exact ⟨fun q => ⟨pos,q.1,q.2⟩,fun q => ⟨q.divisions,q.trailing⟩⟩
    · intro m keep r hr t ht
      rw [keep r hr t ht]
      simp only [partialBlock,normalized,afterPivot]
      repeat' first | rfl | omega | split
  next neg =>
    refine ⟨⟨fun h => ?_,fun ok => False.elim (neg ok.positive)⟩,fun h => ?_⟩ <;>
      contradiction

/-- At prefix k, columns before k are frozen. The rest is the
Hermitian trailing block restricted to its row-major lower half. -/
def pivots (x : Square) : Nat → Square
  | 0 => x
  | k+1 => afterPivot (pivots x k) k

def Complete (n : Nat) (x : Square) :=
  ∀ k < n, PivotOK n k (pivots x k)

theorem physical_ldl (h : Stores n a x) :
    Reaches (Complete n x) (fun m => Stores n m (pivots x n)) (ldlSpec n a) := by
  unfold ldlSpec
  have hh := scan (columnSpec n) (fun k => PivotOK n k (pivots x k))
    (fun i m => Stores n m (pivots x i)) n 0 ⟨a,true⟩ (fun _ => h)
    (fun i _ hi m hi' => pivot_sweep (by omega) hi')
  rw [Nat.zero_add] at hh
  exact hh.weaken ⟨fun q i hi => q.2 _ (Nat.zero_le _) hi,fun q => ⟨rfl,fun i _ => q i⟩⟩ (fun _ => id)

theorem frozen {r t : Nat} (hl : t < k) (hs : k ≤ n) :
    pivots x n r t = pivots x k r t := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ,pivots,afterPivot,ite_eq_right (by omega),ite_eq_right (by omega),ih]

end ExpLUT.LDL
