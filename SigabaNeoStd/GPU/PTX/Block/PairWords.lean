import SigabaNeoStd.GPU.PTX.Block.MaximumMemory

/-! # Aligned vector accesses to two adjacent words of a heap region -/

namespace PtxSym.Block.Word

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec Scalar

variable {M : Mem} {k w a b u v : ℕ} {R : Loc → Prop} {e : Env Reg Loc} {sp : Win}

def heapBytes (k b w : ℕ) := (List.range w).map fun j => Loc.heap k (b+j)

private theorem map_ok {α β : Type} (l : List α) (g : α → β) (f : α → Option β) :
    l.mapM f = some (l.map g) ↔ ∀ j ∈ l, f j = some (g j) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases h : f x with
    | none => simp [h]
    | some y =>
      cases hl : l.mapM f <;> simp [h,hl] at ih ⊢
      all_goals grind

theorem pair_elems (loc : e.elems sp (w*2) 1 a = some [heapBytes k b (w*2)]) :
    e.elems sp w 2 a = some [heapBytes k b w,heapBytes k (b+w) w] := by
  have eq := single_bytes loc
  unfold Env.bytes heapBytes at eq
  unfold Env.elems heapBytes
  cases ok : (e.locate sp (w*2) a).isSome <;> simp [ok] at eq
  have hit := (map_ok _ _ _).mp eq
  have lo : ((List.range w).mapM fun j => e.locate sp 1 (a+j)) =
      some ((List.range w).map fun j => Loc.heap k (b+j)) := by
    rw [map_ok]
    intro j hj
    simp only [List.mem_range] at hj
    exact hit j (List.mem_range.mpr (by omega))
  have hi : ((List.range w).mapM fun j => e.locate sp 1 (a+w+j)) =
      some ((List.range w).map fun j => Loc.heap k (b+w+j)) := by
    rw [map_ok]
    intro j hj
    simp only [List.mem_range] at hj
    rw [Nat.add_assoc,Nat.add_assoc]
    exact hit (w+j) (List.mem_range.mpr (by omega))
  simp [show List.range 2 = [0,1] by rfl,lo,hi]

private theorem At.cons {ls : List (List Loc)} {us : List UInt64}
    (h : At M k b w u) (size : u < 2^64)
    (allow : ∀ l, bytes k b w l → R l)
    (rest : Reads R M w ls us) :
    Reads R M w (heapBytes k b w::ls) (UInt64.ofNat u::us) := by
  have hu : (UInt64.ofNat u).toNat = u := (UInt64.toNat_ofNat').trans (Nat.mod_eq_of_lt size)
  refine .cons (by simp [heapBytes]) ?_ (hu.symm ▸ h.1) ?_ rest
  · intro l hl
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    exact allow _ ⟨j,List.mem_range.mp hj,rfl⟩
  · intro j l hj
    rw [heapBytes,List.getElem?_map] at hj
    obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hi
    rw [List.getElem_range,hu]
    exact h.2 _ (by simpa using lt)

theorem At.vector (lo : At M k b w u) (hi : At M k (b+w) w v)
    (hw : w ≤ 8) (loc : e.elems sp (w*2) 1 a = some [heapBytes k b (w*2)])
    (allow : ∀ l, bytes k b (w*2) l → R l) :
    VectorAt e R M sp w a [u,v] := by
  have bound : 2^(8*w) ≤ 2^64 := Nat.pow_le_pow_right (by decide) (by omega)
  have lu := lo.1.trans_le bound
  have lv := hi.1.trans_le bound
  have hu : (UInt64.ofNat u).toNat = u := (UInt64.toNat_ofNat').trans (Nat.mod_eq_of_lt lu)
  have hv : (UInt64.ofNat v).toNat = v := (UInt64.toNat_ofNat').trans (Nat.mod_eq_of_lt lv)
  refine ⟨[UInt64.ofNat u,UInt64.ofNat v],by simp only [List.map_cons,List.map_nil,hu,hv],
    _,pair_elems loc,lo.cons lu ?_ (hi.cons lv ?_ .nil)⟩
  · rintro _ ⟨j,hj,rfl⟩
    exact allow _ ⟨j,by omega,rfl⟩
  · rintro _ ⟨j,hj,rfl⟩
    exact allow _ ⟨w+j,by omega,by rw [Nat.add_assoc]⟩

end PtxSym.Block.Word
