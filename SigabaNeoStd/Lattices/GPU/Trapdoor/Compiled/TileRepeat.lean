import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TilePair
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileQuadForward
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileQuadInverse

/-! # The two trips of a radix-two pass and the single radix-four trip -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


theorem firstTrip (h : b.Tiled κ) (a : b.Lane) :
    advanceIndex b a = a.val+b.m ∧
    taken (ltU 32 (advanceIndex b a) (b.n/2)) = true ∧
    taken (ltU 32 (advanceIndex b a) b.m) = false := by
  have := h.hi
  have := h.exact
  rw [advanceIndex,Nat.mod_eq_of_lt (by omega),lt_branch (by omega) (by omega),
    lt_branch (by omega) (by omega),decide_eq_true (by omega),decide_eq_false (by omega)]
  exact ⟨rfl,rfl,rfl⟩

theorem secondTrip (h : b.Tiled κ) (a : b.Lane) :
    taken (ltU 32 (advanceIndex b (a.val+b.m)) (b.n/2)) = false := by
  have := h.hi
  have := h.exact
  rw [advanceIndex,Nat.mod_eq_of_lt (by omega),lt_branch (by omega) (by omega),
    decide_eq_false (by omega)]

def pairAt (κ : Bool) (b : Plan) (d : Job) (t : b.Tiles) (r g : ℕ) :=
  if κ then I.pairAt b d t r g else F.pairAt b d t r g
def pairNext (κ : Bool) (b : Plan) (d : Job) (t : b.Tiles) (r g : ℕ) :=
  if κ then I.pairNext b d t r g else F.pairNext b d t r g

theorem onePair (w : JobPass κ b d heap t.1 (gap b κ r) 1 v M N) (hg : g < b.n/2) :
    let s := gap b κ r
    Moves (b.fast κ heap) t (fetch b t.1 s 1 g) (cells t.1 s 1 g) M N
      (pairAt κ b d t r g) (pairNext κ b d t r g) := by
  cases κ
  · exact F.onePair w hg
  · exact I.onePair w hg

theorem startPair (x : Round b κ r 1) (t : b.Tiles) :
    Through (b.fast κ heap) t blank blank M (entered κ b d t r) M (pairAt κ b d t r t.2) := by
  cases κ
  · exact F.startPair x t
  · exact I.startPair x t

theorem repeatPair (h : b.Tiled κ) (t : b.Tiles) :
    Through (b.fast κ heap) t blank blank M (pairNext κ b d t r t.2)
      M (pairAt κ b d t r (t.2.val+b.m)) := by
  obtain ⟨e,yes,_⟩ := firstTrip h t.2
  cases κ
  · refine through (C:=ntt_forward_kernel.body) (path:=.block 2 [] (.branch true .stop)) rfl ?_
    exact path%[2,congrArg some yes,rfl,rfl,congrArg some e,kept% 27]
  · refine through (C:=ntt_inverse_kernel.body) (path:=.block 2 [] (.branch true .stop)) rfl ?_
    exact path%[2,congrArg some yes,rfl,rfl,congrArg some e,kept% 28]

theorem stopPair (h : b.Tiled κ) (t : b.Tiles) :
    Through (b.fast κ heap) t blank blank M (pairNext κ b d t r (t.2.val+b.m))
      M (completed κ b d t r) := by
  have no := secondTrip h t.2
  cases κ
  · refine through (C:=ntt_forward_kernel.body) (path:=.block 2 [] (.branch false .stop)) rfl ?_
    exact path%[2,congrArg some no,rfl,rfl,kept% 21]
  · refine through (C:=ntt_inverse_kernel.body) (path:=.block 2 [] (.branch false .stop)) rfl ?_
    exact path%[2,congrArg some no,rfl,rfl,kept% 23]

theorem quad (x : Round b κ r 2) (w : JobPass κ b d heap t.1 (gap b κ r) 2 v M N) :
    let s := gap b κ r
    Moves (b.fast κ heap) t (fetch b t.1 s 2 t.2) (cells t.1 s 2 t.2) M N
      (entered κ b d t r) (completed κ b d t r) := by
  have no := (firstTrip x.h t.2).2.2
  cases κ
  · refine Moves.pureStart (F.startQuad x t) ((F.oneQuad (t:=t) w).after ?_)
    refine through (C:=ntt_forward_kernel.body)
      (path:=.block 2 [] (.branch false (.branch true .stop))) rfl ?_
    exact path%[2,congrArg some no,rfl,rfl,rfl,kept% 21]
  · refine Moves.pureStart (I.startQuad x t) ((I.oneQuad (t:=t) w).after ?_)
    refine through (C:=ntt_inverse_kernel.body)
      (path:=.block 2 [] (.branch false (.branch true .stop))) rfl ?_
    exact path%[2,congrArg some no,rfl,rfl,rfl,kept% 23]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
