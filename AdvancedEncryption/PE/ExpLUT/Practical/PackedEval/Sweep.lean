import PE.ExpLUT.Practical.PackedEval.Branch

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}

abbrev Plane := ℕ → ℕ → Buffer
def initialPlane (X : Grid) (b : ℕ) : Plane := fun i j =>
  if i<2 then intt (X i b j) else X i b j

/-- The 60 digits are materialized before any of this column's writes. -/
def writeColumn (K : Pub) (qs : Queries) (e : ℕ) (Y : Plane) (j : ℕ) : Plane :=
  let d := rhsDigits (fun h => Y h j)
  fun i l =>
    if l=j then
      let z := dot (fun k : Fin (2*calendar.tau) => rowHelper K qs e i k) d
      if i<2 then z else add (Y i j) z
    else Y i l

def columnSweep (K : Pub) (qs : Queries) (e : ℕ) (X : Grid) (b n : ℕ) : Plane :=
  (List.range n).foldl (writeColumn K qs e) (initialPlane X b)

theorem sweep_progress (K : Pub) (qs : Queries) (e : ℕ) (X : Grid) (b n : ℕ) :
    ∀ i j, columnSweep K qs e X b n i j =
      if j<n then mixed K qs e X i b j else initialPlane X b i j := by
  induction n with
  | zero => intro i j;simp [columnSweep]
  | succ n ih =>
    intro i j
    have h (s : ℕ) : columnSweep K qs e X b n s n = initialPlane X b s n := by
      rw [ih,ite_eq_right (Nat.lt_irrefl _)]
    have hd : rhsDigits (fun s => columnSweep K qs e X b n s n) =
        rhsDigits (fun s => intt (X s b n)) := by
      funext d
      have hu : d.val < 2*30 := d.isLt
      rw [rhsDigits,rhsDigits,h,initialPlane,ite_eq_left
        (show d.val/calendar.tau < 2 by change d.val/30 < 2;omega)]
    rw [show columnSweep K qs e X b (n+1) = writeColumn K qs e (columnSweep K qs e X b n) n by
      rw [columnSweep,List.range_succ,List.foldl_append];rfl]
    simp only [writeColumn,hd]
    by_cases he : j=n
    · subst j
      simp only [ite_true,h,ite_eq_left (Nat.lt_succ_self n),mixed,initialPlane]
      split <;> rfl
    · rw [ite_eq_right he,ih];split_ifs <;> first | rfl | omega

theorem sweep_result (K : Pub) (qs : Queries) (e : ℕ) (X : Grid) (b i : ℕ) (hj : j<60) :
    columnSweep K qs e X b 60 i j = mixed K qs e X i b j := by
  rw [sweep_progress,ite_eq_left hj]

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
