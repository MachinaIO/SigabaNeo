import SigabaNeoStd.GPU.PTX.Block.Symbolic
import SigabaNeoStd.GPU.PTX.Block.Shared
import SigabaNeoStd.Lattices.GPU.Run.Switching.Transform

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! Shared memory at an interval boundary. A snapshot specifies all
2048 logical words, without placing any constraint on padding bytes. -/

def byteLoc (sym : String) (a : Tile) (c i j : ℕ) := sharedLoc sym c (8*a.slot i+j)

def cell (sym : String) (a : Tile) (c i : ℕ) (l : Loc) := ∃ j < 8, l = byteLoc sym a c i j
def space (sym : String) (c : ℕ) (l : Loc) := ∃ j, l = sharedLoc sym c j
def region (sym : String) (a : Tile) (c : ℕ) (l : Loc) := ∃ i < 2048, cell sym a c i l

def holds (sym : String) (a : Tile) (c : ℕ) (v : Values) (m : Mem) :=
  ∀ i < 2048, ∀ j < 8, m (byteLoc sym a c i j) = .num (bits (v i).toNat (8*j) 8)

def install (sym : String) (a : Tile) (c : ℕ) (v : Values) (m : Mem) : Mem
  | l@(.byte name (some (d,none)) i) =>
    if name = sym ∧ c = d then .num (bits (v (a.unpad (i/8))).toNat (8*(i%8)) 8)
    else m l
  | l => m l

def addressOf (a : Tile) (i : ℕ) := 1024 + 8*a.slot i

variable {sym : String} {a : Tile} {c d i j k off : ℕ} {l : Loc} {m : Mem}
  {x y : UInt64} {R : Loc → Prop} {e : Env Reg Loc} {v : Values}

theorem cell.unique (h : cell sym a c i l) (k : cell sym a d j l) : c = d ∧ i = j := by
  obtain ⟨r,hr,rfl⟩ := h
  obtain ⟨s,hs,h⟩ := k
  simp only [byteLoc,sharedLoc,Loc.byte.injEq,Option.some.injEq,Prod.mk.injEq] at h
  exact ⟨h.2.1.1,a.injective (by omega)⟩

theorem cell.space (h : cell sym a c i l) : space sym c l := by
  obtain ⟨_,_,rfl⟩ := h
  exact ⟨_,rfl⟩

theorem space.unique (h : space sym c l) (k : space sym d l) : c = d := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,h⟩ := k
  exact congrArg Prod.fst (Option.some.inj (Loc.byte.inj h).2.1)

theorem space.free (h : space sym c l) : ¬ro 1 l := by
  obtain ⟨_,rfl⟩ := h
  exact id

theorem space.heap (h : space sym c l) {idx off n : ℕ} : ¬bytes idx off n l := by
  obtain ⟨_,rfl⟩ := h
  rintro ⟨_,_,h⟩
  cases h

theorem region.space (h : region sym a c l) : space sym c l := by
  obtain ⟨_,_,h⟩ := h
  exact h.space

theorem installed (sym : String) (a : Tile) (c : ℕ) (v : Values) (m : Mem) :
    holds sym a c v (install sym a c v m) := by
  intro i _ j hj
  simp [install,byteLoc,sharedLoc,show (8*a.slot i+j)/8 = a.slot i by omega,
    show (8*a.slot i+j)%8 = j by omega]

theorem unchanged (a : Tile) (v : Values) (h : ¬space sym c l) : m l = install sym a c v m l := by
  unfold install
  split
  · split
    · rename_i he
      obtain ⟨rfl,rfl⟩ := he
      exact (h ⟨_,rfl⟩).elim
    · rfl
  · rfl

theorem holds.load (h : holds sym a c v m) (arr : Shared e sym c 1024 16896)
    (hi : i < 2048) (allow : ∀ l, cell sym a c i l → R l) :
    Load e R m (.sp .shared) 8 (addressOf a i) (v i).toNat := by
  have := a.slot_lt hi
  exact Load.of_map (arr.single (w := 8) (off := 8*a.slot i)
    (by decide) (by decide) (by omega) (by omega))
    (fun j hj => allow _ ⟨j,hj,rfl⟩) (v i).toNat_lt (h i hi)

theorem holds.store (h : holds sym a c v m) (arr : Shared e sym c 1024 16896)
    (hi : i < 2048) :
    Store e m (.sp .shared) 8 (addressOf a i) (v i).toNat (cell sym a c i) := by
  have := a.slot_lt hi
  apply Store.of_map (arr.single (w := 8) (off := 8*a.slot i)
    (by decide) (by decide) (by omega) (by omega))
  · exact fun j k eq => Nat.add_left_cancel (Loc.byte.inj eq).2.2
  · exact fun l => Iff.rfl
  · intro j hj
    rw [Nat.mod_eq_of_lt (v i).toNat_lt]
    exact h i hi j hj

end SigabaNeo.Lattices.GPU.Switching
