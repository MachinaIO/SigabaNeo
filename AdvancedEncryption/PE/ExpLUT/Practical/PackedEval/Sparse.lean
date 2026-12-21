import PE.ExpLUT.Practical.PackedEval.Fill
import PE.ExpLUT.Practical.PackedEval.Sums

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}
def first (j : ℕ) := j &&& (2^32-2)
theorem first_eq (hj : j < 30) : first j = 2*(j/2) := by
  interval_cases j <;> decide

theorem dec_zero {x : Buffer} {X : R} (hx : Enc false x X) (hd : d < 30)
    (hz : ∀ i < N, x (tower false (d/2)) i = 0) : Compact.dec calendar d X = 0 := by
  funext i
  change (Compact.digit calendar d X i : ZMod calendar.q) = 0
  rw [← hx.signed hd i]
  change (residue (quotient^[d &&& 1] (centered (tower false (d/2))
    (x (tower false (d/2)) i))) : ZMod calendar.q) = 0
  rw [hz i i.isLt,show centered (tower false (d/2)) 0 = 0 by simp [centered],
    Function.iterate_fixed (show quotient 0 = 0 by decide),show residue 0 = 0 by decide,Int.cast_zero]

theorem gadget_sparse (X : R) (hj : j < 30) (hd : d < 30) (he : d/2 ≠ j/2) :
    Compact.dec calendar d (gadRef X j) = 0 := by
  apply dec_zero (gad_spec (encoded false X) hj) hd
  intro i hi
  have hm := valid (index_tower (big := false) (t := d/2) (by change d/2<15;omega)).1
  have h := ((encoded false X) _ (index_tower (big := false) (t := d/2)
    (by change d/2<15;omega)).1 ⟨i,hi⟩).fit
  change toWords false X (tower false (d/2)) i < _ at h
  have ht := limits hm
  rw [gadget,sparse_weight (by omega) hj he.symm,mul64_eq hm (by omega)
    (pos hm),mul_zero,Nat.zero_mod]

theorem dec_empty (d : ℕ) (hd : d < 30) : Compact.dec calendar d 0 = 0 := by
  refine dec_zero (x := zero) ?_ hd (by intros;rfl)
  intro m hm i
  change Rep m 0 (PackedRing.cast false hm 0)
  rw [map_zero];exact ⟨pos (valid hm),Nat.cast_zero⟩

def pairTerm (A : ℕ → R) (X : R) (k j d : ℕ) :=
  negacyclicMul (A (k*30+d)) (Compact.dec calendar d (gadRef X j))

def twoTerms (A : ℕ → R) (X : R) (k j : ℕ) :=
  ∑ d : Fin 2, pairTerm A X k j (first j + d)

theorem sparse_pair (A : ℕ → R) (X : R) (k : ℕ) (hj : j < 30) :
    (∑ d : Fin 30, pairTerm A X k j d) = twoTerms A X k j := by
  have hf := first_eq hj
  let a : Fin 30 := ⟨first j,by omega⟩
  let b : Fin 30 := ⟨first j+1,by omega⟩
  have hn : a≠b := fun h => by have he : first j = first j+1 := congrArg Fin.val h;omega
  rw [← Finset.sum_subset (Finset.subset_univ ({a,b} : Finset (Fin 30))),Finset.sum_pair hn,
    twoTerms,Fin.sum_univ_two]
  · rfl
  · intro d _ hd
    have he : d.val/2 ≠ j/2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton,Fin.ext_iff,a,b] at hd
      omega
    rw [pairTerm,gadget_sparse _ hj d.isLt he,negacyclicMul_zero]

def applyTable (A : ℕ → R) (X : R) (k j : ℕ) :=
  ∑ d : Fin 30, negacyclicMul (A (k*30+d.val))
    (Compact.dec calendar d (negacyclicMul X (Compact.gad calendar k j)))

theorem full_product (A : ℕ → R) (X : R) (j : ℕ) :
    Compact.product calendar (fun _ => A)
      (fun k j => negacyclicMul X (Compact.gad calendar k j)) 0 j =
    applyTable A X 0 j + applyTable A X 1 j := by
  let F := fun i : Fin (30+30) => negacyclicMul (A i) (Compact.dec calendar (i.val%30)
    (negacyclicMul X (Compact.gad calendar (i.val/30) j)))
  change (∑ i : Fin (30+30), F i) = _
  rw [Fin.sum_univ_add]
  unfold applyTable
  apply congrArg₂ (fun x y : R => x+y)
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [F,Fin.val_castAdd,Nat.mod_eq_of_lt i.isLt,Nat.div_eq_of_lt i.isLt,zero_mul,zero_add]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [F,Fin.val_natAdd,show (30+i.val)%30=i by omega,show (30+i.val)/30=1 by omega,one_mul]

theorem table_product (A : ℕ → R) (s : Fin date.depth) (e : ℕ) (hj : j<60) :
    Compact.product calendar (fun _ => A) (lut date s e) 0 j =
      twoTerms A (lutRef s e) (j/30) (j%30) := by
  have he : lut date s e = fun k j => negacyclicMul (lutRef s e) (Compact.gad calendar k j) :=
    funext fun k => funext fun j => lut_ref s e k j
  rw [he,full_product]
  have hw (k : ℕ) :
      applyTable A (lutRef s e) k j = if k=j/30 then twoTerms A (lutRef s e) k (j%30) else 0 := by
    unfold applyTable
    have h : Compact.gad calendar k j =
        if k=j/30 then Compact.mono 0 (crtWeight calendar (j%30)) else 0 := rfl
    rw [h];split
    · exact sparse_pair _ _ _ (by omega)
    · apply Finset.sum_eq_zero;intro d _
      rw [negacyclicMul_zero,dec_empty _ d.isLt,negacyclicMul_zero]
  rw [hw,hw]
  rcases (show j/30=0 ∨ j/30=1 by omega) with h|h <;> simp [h]

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
