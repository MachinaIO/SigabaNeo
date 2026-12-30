import SigabaNeoStd.Lattices.GPU.Run.Switching.Cells

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! The first DIT stage and last DIF stage use an aligned ld.v2.b64.
DIT writes the pair with st.v2.b64. DIF writes its two halves separately. -/

def adjacent (sym : String) (c i : ℕ) (l : Loc) := cell sym .line c (2*i) l ∨ cell sym .line c (2*i+1) l

variable {sym : String} {a : Tile} {c d i j k off : ℕ} {l : Loc} {m : Mem}
  {x y : UInt64} {R : Loc → Prop} {e : Env Reg Loc} {v : Values}
variable {ls : List (List Loc)} {vs : List UInt64}

private theorem byte_at {p : Loc} (h : (locations sym c 8 (8*i))[j]? = some p) :
    j < 8 ∧ byteLoc sym .line c i j = p := by
  have hj : j < 8 := by simpa [locations] using (List.getElem?_eq_some_iff.mp h).1
  simp only [locations,List.getElem?_map,List.getElem?_range hj,Option.map_some,Option.some.injEq] at h
  exact ⟨hj,h⟩

private theorem consRead (h : holds sym .line c v m) (hi : i < 2048)
    (ok : ∀ l, cell sym .line c i l → R l) (tail : Reads R m 8 ls vs) :
    Reads R m 8 (locations sym c 8 (8*i)::ls) (v i::vs) := by
  refine .cons (by simp [locations]) ?_ (v i).toNat_lt ?_ tail
  · intro l hl
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    exact ok _ ⟨k,List.mem_range.mp hk,rfl⟩
  · intro k p hp
    obtain ⟨hk,rfl⟩ := byte_at hp
    exact h i hi k hk

private theorem consWrite (h : holds sym .line c v m) (hi : i < 2048)
    (tail : Writes m 8 ls vs) :
    Writes m 8 (locations sym c 8 (8*i)::ls) (v i::vs) := by
  refine .cons (by simp [locations]) (List.nodup_range.map ?_) ?_ tail
  · intro j k eq
    exact Nat.add_left_cancel (Loc.byte.inj eq).2.2
  · intro k p hp
    obtain ⟨hk,rfl⟩ := byte_at hp
    rw [Nat.mod_eq_of_lt (v i).toNat_lt]
    exact h i hi k hk

private theorem transaction (arr : Shared e sym c 1024 16896) (hi : i < 1024) :
    e.elems (.sp .shared) 8 2 (addressOf .line (2*i)) =
    some [locations sym c 8 (8*(2*i)),locations sym c 8 (8*(2*i+1))] := by
  have he := arr.elements (w := 8) (n := 2) (off := 8*(2*i))
    (by decide) (by decide) (by omega) (by omega)
  refine he.trans ?_
  change some [locations _ _ _ (8*(2*i)+0*8),locations _ _ _ (8*(2*i)+1*8)] = _
  rw [Nat.zero_mul,Nat.add_zero,show 8*(2*i)+1*8 = 8*(2*i+1) by omega]

theorem holds.read2 (h : holds sym .line c v m) (arr : Shared e sym c 1024 16896)
    (hi : i < 1024) (allow : ∀ l, adjacent sym c i l → R l) :
    ReadVector e R m (.sp .shared) 8 (addressOf .line (2*i)) [v (2*i),v (2*i+1)] :=
  ⟨_,transaction arr hi,consRead h (by omega) (fun _ a => allow _ (.inl a))
    (consRead h (by omega) (fun _ a => allow _ (.inr a)) .nil)⟩

theorem holds.write2 (h : holds sym .line c v m) (arr : Shared e sym c 1024 16896)
    (hi : i < 1024) :
    WriteVector e m (.sp .shared) 8 (addressOf .line (2*i)) [v (2*i),v (2*i+1)] (adjacent sym c i) := by
  refine ⟨_,transaction arr hi,consWrite h (by omega) (consWrite h (by omega) .nil),?_⟩
  intro l
  simp [locations,adjacent,cell,byteLoc,Tile.slot,eq_comm (a := l)]

theorem Pass.first (i k : ℕ) : Pass.s1.place i k = 2*i+k := by
  simp [Pass.place,Pass.half,Nat.mod_one]

end SigabaNeo.Lattices.GPU.Switching
