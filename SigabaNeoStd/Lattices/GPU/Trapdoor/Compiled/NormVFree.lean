import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVImage

/-! # Separation of source planes, vector and partial sums across all blocks -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

variable {s : Shape} {src dst i j : ℕ} {heap : List Alloc} {t : Lanes s}
  {f g : ℕ → ℕ} {v : ℕ → ℤ} {M N : Mem}


variable {l : Loc} {c : Fin (count s)}

def reads (s : Shape) (c : Fin (count s)) (l : Loc) := area c l ∨ input s l

theorem savedAt (z : save s t l) :
    index t.1 t.2 < s.cells ∧ bytes 3 (s.v+16*index t.1 t.2) 16 l := by
  unfold save at z
  split at z
  · exact ⟨by assumption,z⟩
  · exact z.elim

theorem bounds (s : Shape) :
    plane s 0 = s.drawBytes+8*width s ∧ plane s 1 = s.drawBytes+12*width s ∧
    origin s = s.drawBytes+16*width s := by
  simp [plane,origin,width,Shape.right,Shape.left,Nat.mul_assoc]

theorem privateVec (s : Shape) : Private (input s) (save s) where
  free := by
    intro t l a
    obtain ⟨lt,i,hi,rfl⟩ := savedAt a
    obtain ⟨e0,e1,_⟩ := bounds s
    unfold Shape.drawBytes Shape.drawStatus at e0 e1
    rintro (⟨_,_,e⟩|⟨j,hj,e⟩|⟨j,hj,e⟩)
    · cases e
    all_goals have := (Loc.heap.inj e).2; omega
  unique := by
    intro t u l a b
    obtain ⟨_,i,hi,rfl⟩ := savedAt a
    obtain ⟨_,j,hj,e⟩ := savedAt b
    have := (Loc.heap.inj e).2
    exact unique t u (by omega)
  inputs := by
    rintro c _ a (⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩)
    · obtain ⟨_,h⟩ := a
      obtain ⟨_,_,e⟩ := owns h
      cases e
    · exact no_heap a rfl
    · exact no_heap a rfl
  outputs := by
    intro c t l a b
    obtain ⟨_,_,_,rfl⟩ := savedAt b
    exact no_heap a rfl

theorem separate (s : Shape) : Separate (input s) (save s) (outputs s) where
  inputs := privateVec s
  writes := by
    rintro c _ ⟨_,_,i,hi,rfl⟩
    obtain ⟨e0,e1,e2⟩ := bounds s
    rintro (⟨_,_,e⟩|⟨j,hj,e⟩|⟨j,hj,e⟩)
    · cases e
    all_goals have := (Loc.heap.inj e).2; unfold location at this; omega
  exclusive := by
    rintro c d _ ⟨j,_,i,hi,rfl⟩ ⟨p,_,k,hk,e⟩
    have := (Loc.heap.inj e).2
    unfold location at this
    exact Fin.ext (Coordinates.split_eq (i:=j) (j:=p) (tile_lt c) (tile_lt d) (by omega)).2
  different := by
    rintro c t _ ⟨_,_,i,hi,rfl⟩ b
    obtain ⟨lt,j,hj,e⟩ := savedAt b
    have := (Loc.heap.inj e).2
    unfold location origin Shape.drawBytes Shape.drawStatus at this
    omega
  heap := by
    rintro c d _ ⟨_,_,_,_,rfl⟩ a
    exact no_heap a rfl

theorem independent (hj : j < passes s) (c : Fin (count s)) :
    Pass.Independent (reads s c) (writes s j) where
  free := by
    intro t l a
    have b : outputs s t.1 l := ⟨j,hj,(only_leader a).2⟩
    exact fun h => h.elim ((separate s).heap _ _ _ b) ((separate s).writes _ _ b)
  unique := by
    intro t u l a b
    obtain ⟨ht,a⟩ := only_leader a
    obtain ⟨hu,b⟩ := only_leader b
    exact Prod.ext ((separate s).exclusive _ _ l ⟨j,hj,a⟩ ⟨j,hj,b⟩)
      (Fin.ext (ht.trans hu.symm))

theorem stable (a : issued (writes s j) c l) {k : ℕ} :
    memoryAt s M f g i l = memoryAt s M f g k l := by
  rw [issued_eq] at a
  obtain ⟨_,_,rfl⟩ := a
  rfl

theorem unchanged (h : ¬∃ c, touched (save s) (outputs s) c l) :
    memoryAt s M f g j l = M l := by
  rw [memoryAt,installed_frame (fun ⟨c,hc⟩ => h ⟨c,.inl (.inr hc)⟩),heapImage,
    writeArray_frame,writeArray_frame]
  · intro a ha b
    obtain ⟨t,rfl⟩ := cover ha
    exact h ⟨t.1,.inl (.inl ⟨t,rfl,by rwa [save,ite_eq_left ha]⟩)⟩
  · intro a ha b
    have pos : 0 < s.tiles := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt ha)
    let c : Fin (count s) := ⟨a%s.tiles,by simpa [count] using Nat.mod_lt a pos⟩
    refine h ⟨c,.inr ⟨a/s.tiles,(Nat.div_lt_iff_lt_mul pos).mpr ?_,?_⟩⟩
    · rwa [Nat.mul_comm]
    · unfold partialAt location
      simp only [c,Nat.div_add_mod]
      exact b

theorem fixed (a : input s l) : M l = memoryAt s M f g j l :=
  (unchanged (fun ⟨c,b⟩ => (separate s).free c l b a)).symm

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
