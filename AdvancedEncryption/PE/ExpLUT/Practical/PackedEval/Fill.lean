import PE.ExpLUT.Practical.PackedEval.Table

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}
def write (s e : ℕ) (x : Buffer) (u : ℕ) : Buffer := fun m i =>
  let a := addr s e u
  if i = a%N then
    (if a≥N then minus else plus) m (x m i) (lutWord m s u)
  else x m i

def fill (s e n : ℕ) := (List.range n).foldl (write s e) zero

theorem write_spec {x : Buffer} {X : R} (hx : Enc false x X) (s e : ℕ) (hu : u<256) :
    Enc false (write s e x u) (X + entry s e u) := by
  intro m hm i
  have hi := hx m hm i
  let f : ZMod calendar.q →+* ZMod m := PackedRing.cast false hm
  have ha := (addr_ok hu s e).1
  have hb : addr s e u % N = expo s e u % N := by unfold N;omega
  have hv : Rep m (lutWord m s u) (f (amplitude s u)) := amp_rep hm s u
  change Rep m _ (f (X i + entry s e u i))
  erw [map_add,entry,Compact.mono]
  dsimp only [write]
  by_cases h : i.val=addr s e u%N
  · erw [ite_eq_left h,ite_eq_left (h.trans hb)]
    by_cases hh : addr s e u < N
    · erw [ite_eq_right (not_le.mpr hh),ite_eq_left (show expo s e u%(2*calendar.n)<calendar.n from ha ▸ hh)]
      exact hi.plus hv (valid hm)
    · have h' : ¬expo s e u%(2*calendar.n)<calendar.n := by change ¬expo s e u%65536<N;erw [←ha];exact hh
      erw [ite_eq_left (le_of_not_gt hh),ite_eq_right h',map_neg,← sub_eq_add_neg]
      exact hi.minus hv (valid hm)
  · erw [ite_eq_right h,ite_eq_right (show i.val≠expo s e u%calendar.n from hb ▸ h),map_zero,add_zero]
    exact hi

theorem fill_spec (s e : ℕ) (hn : n ≤ 256) :
    Enc false (fill s e n) (∑ u ∈ Finset.range n, entry s e u) := by
  induction n with
  | zero =>
    erw [Finset.range_zero,Finset.sum_empty]
    intro m hm i
    change Rep m 0 (PackedRing.cast false hm 0)
    erw [map_zero];exact ⟨pos (valid hm),Nat.cast_zero⟩
  | succ n ih =>
    erw [fill,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,Finset.sum_range_succ]
    exact write_spec (ih (by omega)) s e hn

theorem filled (s e : ℕ) : Enc false (fill s e 256) (lutRef s e) := by
  erw [lutRef,Fin.sum_univ_eq_sum_range];exact fill_spec s e le_rfl

theorem mul_mono (X : R) (y : ZMod calendar.q) (i : Fin calendar.n) :
    negacyclicMul X (Compact.mono 0 y) i = X i * y := by
  let z : Fin calendar.n := ⟨0,by decide⟩
  change (∑ j : Fin calendar.n, rotMatrix X i j * Compact.mono 0 y j) = _
  erw [Finset.sum_eq_single z]
  · simp only [z,rotMatrix,Matrix.of_apply,Nat.zero_le,dite_true,Nat.sub_zero,Fin.eta,Compact.mono,
      Nat.zero_mod,ite_true,show 0 < calendar.n by decide]
  · intro j _ h
    have he : j.val ≠ 0 := fun he => h (Fin.ext he)
    simp [Compact.mono,he]
  · simp

def gadget (x : Buffer) (j : ℕ) : Buffer := fun m i => mul64 m (x m i) (weight j m)
def gadRef (X : R) (j : ℕ) := negacyclicMul X (Compact.mono 0 (crtWeight calendar j))

theorem gad_spec {x : Buffer} {X : R} (hx : Enc false x X) (hj : j < 30) :
    Enc false (gadget x j) (gadRef X j) := by
  intro m hm i
  let f : ZMod calendar.q →+* ZMod m := PackedRing.cast false hm
  change Rep m _ (f (gadRef X j i))
  erw [gadRef,mul_mono,map_mul]
  exact (hx _ hm i).wide (weight_cast hm hj) (valid hm)

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
