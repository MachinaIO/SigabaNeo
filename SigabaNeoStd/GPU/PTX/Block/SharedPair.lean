import SigabaNeoStd.GPU.PTX.Block.Shared

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! Aligned two-word transfers in a flat shared array. The address check covers
both elements together. The footprint only contains their sixteen bytes. -/

namespace Shared

def cell (sym : String) (c i : ℕ) (l : Loc) := ∃ j < 8, l = sharedLoc sym c (8*i+j)
def adjacent (sym : String) (c i : ℕ) (l : Loc) := cell sym c (2*i) l ∨ cell sym c (2*i+1) l

def holds (sym : String) (c n : ℕ) (v : ℕ → UInt64) (m : Mem) :=
  ∀ i < n, ∀ j < 8, m (sharedLoc sym c (8*i+j)) = .num (bits (v i).toNat (8*j) 8)

variable {sym : String} {c i j n base size : ℕ} {m : Mem}
  {R : Loc → Prop} {e : Env Reg Loc} {v : ℕ → UInt64}
variable {ls : List (List Loc)} {vs : List UInt64}

private theorem byte_at {p : Loc} (h : (locations sym c 8 (8*i))[j]? = some p) :
    j < 8 ∧ sharedLoc sym c (8*i+j) = p := by
  have hj : j < 8 := by simpa [locations] using (List.getElem?_eq_some_iff.mp h).1
  simp only [locations,List.getElem?_map,List.getElem?_range hj,Option.map_some,Option.some.injEq] at h
  exact ⟨hj,h⟩

private theorem consRead (h : holds sym c n v m) (hi : i < n)
    (ok : ∀ l, cell sym c i l → R l) (tail : Reads R m 8 ls vs) :
    Reads R m 8 (locations sym c 8 (8*i)::ls) (v i::vs) := by
  refine .cons (by simp [locations]) ?_ (v i).toNat_lt ?_ tail
  · intro l hl
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    exact ok _ ⟨k,List.mem_range.mp hk,rfl⟩
  · intro k p hp
    obtain ⟨hk,rfl⟩ := byte_at hp
    exact h i hi k hk

private theorem consWrite (h : holds sym c n v m) (hi : i < n)
    (tail : Writes m 8 ls vs) :
    Writes m 8 (locations sym c 8 (8*i)::ls) (v i::vs) := by
  refine .cons (by simp [locations]) (List.nodup_range.map ?_) ?_ tail
  · intro j k eq
    exact Nat.add_left_cancel (Loc.byte.inj eq).2.2
  · intro k p hp
    obtain ⟨hk,rfl⟩ := byte_at hp
    rw [Nat.mod_eq_of_lt (v i).toNat_lt]
    exact h i hi k hk

private theorem transaction (arr : Shared e sym c base size) (hi : 8*(2*i+2) ≤ size) :
    e.elems (.sp .shared) 8 2 (base + 8*(2*i)) =
    some [locations sym c 8 (8*(2*i)),locations sym c 8 (8*(2*i+1))] := by
  have he := arr.elements (w := 8) (n := 2) (off := 8*(2*i))
    (by decide) (by decide) (by omega) (by omega)
  refine he.trans ?_
  change some [locations _ _ _ (8*(2*i)+0*8),locations _ _ _ (8*(2*i)+1*8)] = _
  rw [Nat.zero_mul,Nat.add_zero,show 8*(2*i)+1*8 = 8*(2*i+1) by omega]

theorem holds.read2 (h : holds sym c n v m) (arr : Shared e sym c base size)
    (fit : 8*(2*i+2) ≤ size) (hi : 2*i+1 < n) (allow : ∀ l, adjacent sym c i l → R l) :
    ReadVector e R m (.sp .shared) 8 (base + 8*(2*i)) [v (2*i),v (2*i+1)] :=
  ⟨_,transaction arr fit,consRead h (by omega) (fun _ a => allow _ (.inl a))
    (consRead h (by omega) (fun _ a => allow _ (.inr a)) .nil)⟩

theorem holds.write2 (h : holds sym c n v m) (arr : Shared e sym c base size)
    (fit : 8*(2*i+2) ≤ size) (hi : 2*i+1 < n) :
    WriteVector e m (.sp .shared) 8 (base + 8*(2*i)) [v (2*i),v (2*i+1)] (adjacent sym c i) := by
  refine ⟨_,transaction arr fit,consWrite h (by omega) (consWrite h (by omega) .nil),?_⟩
  intro l
  simp [locations,adjacent,cell,eq_comm (a := l)]

end Shared

end PtxSym.Block
