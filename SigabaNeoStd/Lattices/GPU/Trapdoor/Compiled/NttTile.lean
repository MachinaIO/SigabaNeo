import SigabaNeoStd.GPU.PTX.Block.Shared
import SigabaNeoStd.GPU.PTX.Block.Symbolic
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttAddress

/-!
# The dynamic shared tile and the four-word ownership of a transform pass

There are 1024 data words, 512 multipliers and 512 high Shoup words.
Only data words are written during a pass.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 540000

open Transform

def symbol := "_ZN6sigaba4mp1212shared_wordsE"

abbrev Tile (e : Env Reg Loc) (c : ℕ) := Shared e symbol c 1024 8192

def slot (c i : ℕ) (l : Loc) := ∃ j < 4, l = sharedLoc symbol c (4*i+j)
def bank (c : ℕ) (l : Loc) := ∃ i < 1024, slot c i l
def tables (c : ℕ) (l : Loc) := ∃ i, 1024 ≤ i ∧ i < 2048 ∧ slot c i l
def cells (c s g : ℕ) := [slot c (Ownership.position s g 0),
  slot c (Ownership.position s g 1),slot c (Ownership.position s g 2),
  slot c (Ownership.position s g 3)]
def reads (c s g : ℕ) (l : Loc) := tables c l ∨ written (cells c s g) l

/-- The address as it occurs in a zero-displacement PTX shared access. -/
def atSlot (i : ℕ) := (low32 (off (u (1024+4*i)) 0)).toNat

def stored (M : Mem) (c i : ℕ) (v : UInt64) : Prop :=
  v.toNat < 2^32 ∧ ∀ j < 4, M (sharedLoc symbol c (4*i+j)) = .num (bits v.toNat (8*j) 8)

variable {c d i j s g k : ℕ} {l : Loc} {e : Env Reg Loc} {M : Mem} {w : UInt64}
  {R : WriteSet}

theorem atSlot_eq (hi : i < 2048) : atSlot i = 1024+4*i := by
  change (low32 (u (1024+4*i))).toNat = _
  rw [low32_toNat,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem stored.load (h : stored M c i w) (arr : Tile e c) (hi : i < 2048)
    (hr : ∀ l, slot c i l → R l) :
    Load e R M (.sp .shared) 4 (atSlot i) w.toNat := by
  rw [atSlot_eq hi]
  exact Load.of_map (f := fun j => sharedLoc symbol c (4*i+j))
    (arr.single (by decide) (by decide) (by omega) (by omega))
    (fun j hj => hr _ ⟨j,hj,rfl⟩) h.1 h.2

theorem stored.store (h : stored M c i w) (arr : Tile e c) (hi : i < 2048) :
    Store e M (.sp .shared) 4 (atSlot i) w.toNat (slot c i) := by
  rw [atSlot_eq hi]
  refine Store.of_map (f := fun j => sharedLoc symbol c (4*i+j))
    (arr.single (by decide) (by decide) (by omega) (by omega))
    (fun _ _ eq => Nat.add_left_cancel (Loc.byte.inj eq).2.2) (fun _ => Iff.rfl) ?_
  rw [Nat.mod_eq_of_lt h.1]
  exact h.2

theorem slot_unique (hi : slot c i l) (hj : slot d j l) : c = d ∧ i = j := by
  obtain ⟨a,ha,rfl⟩ := hi
  obtain ⟨b,hb,eq⟩ := hj
  have hx := Loc.byte.inj eq
  exact ⟨(Prod.mk.inj (Option.some.inj hx.2.1)).1,by have := hx.2.2; omega⟩

theorem written_iff : written (cells c s g) l ↔ ∃ k < 4, slot c (Ownership.position s g k) l := by
  constructor
  · rintro (h|h|h|h|h)
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
    · exact ⟨3,by decide,h⟩
    · exact h.elim
  · rintro ⟨k,hk,h⟩
    interval_cases k <;> simp [cells,written,h]

theorem bank.excludes (v : bank c l) (t : tables d l) : False := by
  obtain ⟨_,hi,h⟩ := v
  obtain ⟨_,hj,_,f⟩ := t
  have := (slot_unique h f).2
  omega

theorem in_bank (hs : Ownership.Pass s) (hg : g < 256)
    (v : written (cells c s g) l) : bank c l := by
  obtain ⟨k,hk,u⟩ := written_iff.mp v
  exact ⟨_,Ownership.position_lt hs hg hk,u⟩

theorem owned {g' : ℕ} (hs : Ownership.Pass s)
    (v : written (cells c s g) l) (v' : written (cells d s g') l) :
    c = d ∧ g = g' := by
  obtain ⟨k,hk,h⟩ := written_iff.mp v
  obtain ⟨j,hj,f⟩ := written_iff.mp v'
  obtain ⟨rfl,hp⟩ := slot_unique h f
  exact ⟨rfl,(Ownership.position_injective hs hk hj hp).1⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
