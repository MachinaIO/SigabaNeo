import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileLoadForward
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileLoadInverse

/-! # Coverage of all eight shared words deposited by a lane -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


def written (b : Plan) (c : ℕ) (a : b.Lane) (l : Loc) :=
  ∃ k < 8, item b c a k l

theorem writes (h : b.Tiled κ) (l : Loc) :
    copied b i a l ∨ item b i a 0 l ∨ item b i a 1 l ∨ item b i a 2 l ∨ item b i a 3 l ↔
    written b i a l := by
  have e := h.exact
  have f : idx b a 4 = a.val+b.n := by unfold idx; omega
  have g : idx b a 5 = a.val+b.m+b.n := by unfold idx; omega
  have j : idx b a 6 = a.val+(b.n/2+b.n) := by unfold idx; omega
  have k : idx b a 7 = a.val+b.m+(b.n/2+b.n) := by unfold idx; omega
  have eq : copied b i a l ↔ item b i a 4 l ∨ item b i a 6 l ∨ item b i a 5 l ∨ item b i a 7 l := by
    simp only [copied,pairCells,item,f,g,j,k]
  rw [eq]
  constructor
  · rintro ((h|h|h|h)|h|h|h|h)
    · exact ⟨4,by decide,h⟩
    · exact ⟨6,by decide,h⟩
    · exact ⟨5,by decide,h⟩
    · exact ⟨7,by decide,h⟩
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
    · exact ⟨3,by decide,h⟩
  · rintro ⟨q,hq,x⟩
    interval_cases q <;> tauto

theorem within (h : b.Tiled κ) {l : Loc} (w : written b i a l) : area b i l := by
  obtain ⟨k,hk,x⟩ := w
  have le := Nat.mul_le_mul_left b.m hk
  rw [Nat.mul_succ] at le
  have := h.exact
  exact ⟨_,show idx b a k < 2*b.n by unfold idx;omega,x⟩

theorem cover (h : b.Tiled κ) (l : Loc) : area b i l ↔ ∃ a : b.Lane, written b i a l := by
  constructor
  · rintro ⟨k,hk,x⟩
    have := h.exact
    have pos : 0 < b.m := by have := h.m32; omega
    refine ⟨⟨_,Nat.mod_lt k pos⟩,k/b.m,(Nat.div_lt_iff_lt_mul pos).mpr (by omega),?_⟩
    change cell i (k%b.m+b.m*(k/b.m)) l
    rwa [Nat.mod_add_div]
  · exact fun ⟨_,w⟩ => within h w

theorem unique {l : Loc} {a' : b.Lane} (w : written b i a l) (w' : written b i a' l) : a = a' := by
  obtain ⟨p,_,x⟩ := w
  obtain ⟨q,_,y⟩ := w'
  apply Fin.ext
  rw [← idx_mod b a p,(SharedArray.sameCell x y).2,idx_mod]

theorem copyFree (h : b.Tiled κ) (l : Loc) (x : copied b i a l) : ¬d.read b l :=
  area_read (within h ((writes h _).mp (.inl x)))

def loaded (κ : Bool) (b : Plan) (d : Job) (t : b.Tiles) :=
  if κ then I.cut4 b d t else F.cut4 b d t

theorem copy (u : Ready κ b d heap t.1) :
    let P := b.fast κ heap
    Moves P t (d.read b) (written b t.1 t.2) P.init (firstBuffer b d κ heap)
      (P.env t).start (loaded κ b d t) := by
  cases κ
  · have roots := Moves.before (F.start (t:=t) u) (F.stageRoots (t:=t) u)
    have inputs := Moves.before (F.locateRow (t:=t) u)
      ((F.load0 (t:=t) u).chain ((F.load1 (t:=t) u).chain
        ((F.load2 (t:=t) u).chain (F.load3 (t:=t) u) (readFree u.h _ (by decide)))
          (readFree u.h _ (by decide))) (readFree u.h _ (by decide)))
    exact (roots.chain inputs (copyFree u.h)).cast (writes u.h)
  · have roots := Moves.before (I.start (t:=t) u) (I.stageRoots (t:=t) u)
    have inputs := Moves.before (I.locateRow (t:=t) u)
      ((I.load0 (t:=t) u).chain ((I.load1 (t:=t) u).chain
        ((I.load2 (t:=t) u).chain (I.load3 (t:=t) u) (readFree u.h _ (by decide)))
          (readFree u.h _ (by decide))) (readFree u.h _ (by decide)))
    exact (roots.chain inputs (copyFree u.h)).cast (writes u.h)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
