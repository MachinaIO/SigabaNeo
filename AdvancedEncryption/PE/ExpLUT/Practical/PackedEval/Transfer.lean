import PE.ExpLUT.Practical.PackedEval.Access
import PE.ExpLUT.Practical.PackedEval.Calls
import PE.ExpLUT.Practical.PackedEval.Output

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}

/-- Word identities for contiguous Family transfers. -/
theorem grid_word (X : Grid) (hc : c=1 ∨ c=16) (hb : b<c)
    (r : ℕ) (hj : j<60) (ht : t<15) (hi : i<N) :
    flattenGrid X c (r*(c*60*P)+(b*60+j)*P+t*N+i) = X r b j (tower false t) i := by
  have h := parent_address (r:=r) hc hb (Nat.lt_succ_self r) hj ht hi
  have he : r*(c*60*P)+(b*60+j)*P+t*N+i = offset false (r*c*60+b*60+j) t i := by
    simp only [offset,width,N,P,Bool.false_eq_true,ite_false];ring
  rw [flattenGrid,he,store_at _ _ ht hi]
  rw [he] at h
  have hs : offset false (r*c*60+b*60+j) t i/P = r*c*60+b*60+j := by
    simp only [offset,width,N,P,Bool.false_eq_true,ite_false] at *;omega
  dsimp only at h
  rw [hs] at h
  rw [h.2.1,h.2.2.1,h.2.2.2.1]

theorem select_parent (K : Pub) (qs : Queries) (root : Grid) (hl : l<16)
    (r : ℕ) (hj : j<60) (ht : t<15) (hi : i<N) :
    flattenGrid (parentsGrid K qs root) 16 ((r*16+l)*60*P+j*P+t*N+i) =
    flattenGrid (if l=0 then root else branch K qs root (1+l)) 1 (r*60*P+j*P+t*N+i) := by
  rw [show (r*16+l)*60*P+j*P+t*N+i=r*(16*60*P)+(l*60+j)*P+t*N+i by ring,
      show r*60*P+j*P+t*N+i=r*(1*60*P)+(0*60+j)*P+t*N+i by ring,
      grid_word _ (Or.inr rfl) hl _ hj ht hi,grid_word _ (Or.inl rfl) (by decide) _ hj ht hi]
  unfold parentsGrid digitBranch
  by_cases h : l=0
  · simp only [ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h,(radix_pkg (by decide : 0<2) hl h).2.2.2.1 rfl]

theorem select_child (K : Pub) (qs : Queries) (root : Grid) (hd : d<16)
    (hl : l<16) (r : ℕ) (hj : j<60) (ht : t<15) (hi : i<N) :
    let x := parentsGrid K qs root
    flattenGrid (if d=0 then x else branch K qs x (16+d)) 16 ((r*16+l)*60*P+j*P+t*N+i) =
      children K qs root d r l j (tower false t) i := by
  dsimp only
  rw [show (r*16+l)*60*P+j*P+t*N+i=r*(16*60*P)+(l*60+j)*P+t*N+i by ring,
      grid_word _ (Or.inr rfl) hl _ hj ht hi]
  unfold children digitBranch
  by_cases h : d=0
  · simp only [ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h,(radix_pkg (by decide : 1<2) hd h).2.2.2.2 rfl]

theorem mac_copy (hc : c=1 ∨ c=16) (hb : b<c) (hr : r<2+n)
    (ha : a=0 ∨ a=30) :
    let stride := c*60*P
    let u := r*stride+(b*60+a)*P
    u+30*P≤(2+n)*stride ∧ u/P/60/c=r ∧ u/P/60%c=b ∧ u/P%60=a ∧
      b*30+30≤c*30 ∧ r*stride+stride≤(2+n)*stride := by
  rcases hc with rfl|rfl <;> unfold P <;> omega

theorem switch_copy (hc : c=1 ∨ c=16) (hb : b<c) (hr : r<2+n)
    (hj : j<60) :
    let stride := c*60*P
    let u := r*stride+b*60*P
    u+60*P≤(2+n)*stride ∧ u+j*P = r*stride+(b*60+j)*P ∧
      (u+j*P)/P/60/c=r ∧ (u+j*P)/P/60%c=b ∧ (u+j*P)/P%60=j := by
  rcases hc with rfl|rfl <;> unfold P <;> omega

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
