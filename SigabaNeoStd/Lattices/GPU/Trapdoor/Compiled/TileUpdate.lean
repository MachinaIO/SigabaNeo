import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileBarrier

/-! # Loop update and last-barrier selection -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


def left (κ : Bool) (r : ℕ) := r - Tile.bits κ r
def update (b : Plan) (κ : Bool) (r : ℕ) := warpLocal b.n.log2 κ r
def changed (κ : Bool) (b : Plan) (d : Job) (t : b.Tiles) (r : ℕ) :=
  if left κ r = 0 then finishAt κ b d t
  else testing κ b d t (left κ r) (update b κ r)

theorem fewer (κ : Bool) (hr : 0 < r) : left κ r < r := by
  have := bits_ok κ hr
  unfold left
  omega

theorem testNext {a : ℕ} (lim : r < 2^32) (hr : 0 < r)
    (ht : a = Tile.bits κ r) :
    let u := AluOp.apply (.sub 32) [r,a]
    u = left κ r ∧
    taken (AluOp.apply (.setp .ne 32 true) [u,0]) = decide (left κ r ≠ 0) := by
  have h := bits_ok κ hr
  have e : AluOp.apply (.sub 32) [r,a] = left κ r := by rw [ht,sub_eq lim h.2];rfl
  refine ⟨e,?_⟩
  rw [e,signed_ne ((fewer κ hr).trans lim) (by decide),taken_bit]

theorem invGap (h : b.Tiled true) (hr : 0 < r) (hl : r ≤ b.n.log2) :
    (inverseBits r+gap b true r)%2^32 = gap b true (left true r) := by
  have := h.high
  have := bits_ok true hr
  rw [invBits_eq (by omega)]
  simp only [gap,Tile.shift,ite_true,left]
  omega

theorem nextPass (h : b.Tiled κ) (hr : 0 < r) (hl : r ≤ b.n.log2) (t : b.Tiles) :
    Through (b.fast κ heap) t blank blank M (completed κ b d t r)
      M (changed κ b d t r) := by
  have lim : r < 2^32 := by have := h.high;omega
  cases κ
  · obtain ⟨e,g⟩ := testNext (κ:=false) lim hr rfl
    rw [changed]
    split
    · rename_i last
      have no := g.trans (decide_eq_false (not_not.mpr last))
      refine through (C:=ntt_forward_kernel.body) (path:=.block 3 [] (.branch false .stop)) rfl ?_
      exact path%[3,congrArg some no,rfl,rfl,kept% 16]
    · rename_i more
      have yes := g.trans (decide_eq_true more)
      refine through (C:=ntt_forward_kernel.body) (path:=.block 3 [] (.branch true .stop)) rfl ?_
      exact path%[3,congrArg some yes,rfl,rfl,rfl,congrArg some (checkedPrev (update b false r)),
        rfl,congrArg some e,kept% 16]
  · obtain ⟨e,g⟩ := testNext lim hr (invBits_eq lim)
    rw [changed]
    split
    · rename_i last
      have no := g.trans (decide_eq_false (not_not.mpr last))
      refine through (C:=ntt_inverse_kernel.body) (path:=.block 9 [] (.branch false .stop)) rfl ?_
      exact path%[9,congrArg some no,rfl,rfl,kept% 20]
    · rename_i more
      have yes := g.trans (decide_eq_true more)
      have keep : choose 1 0 (invLocal b r) = bit (update b true r) := by
        rw [invLocal_eq h lim,checkedPrev]; rfl
      refine through (C:=ntt_inverse_kernel.body) (path:=.block 9 [] (.branch true .stop)) rfl ?_
      exact path%[9,congrArg some yes,rfl,rfl,congrArg some keep,rfl,congrArg some (invGap h hr hl),
        congrArg some e,kept% 20]

theorem nextGate (h : b.Tiled κ) (hr : 0 < r) (hl : r ≤ b.n.log2) (t : b.Tiles) :
    Through (b.fast κ heap) t blank blank M (completed κ b d t r)
      M (boundary κ b d t (left κ r) (update b κ r)) := by
  refine (nextPass h hr hl t).chain ?_
  rw [changed]
  split
  · rename_i last
    rw [last]
    exact finalGate h t _
  · rename_i more
    exact arrive h (Nat.pos_of_ne_zero more) ((fewer κ hr).le.trans hl) _ _

theorem toFirstGate (u : Ready κ b d heap t.1) :
    let P := b.fast κ heap
    Moves P t (d.read b) (written b t.1 t.2) P.init (firstBuffer b d κ heap)
      (P.env t).start (boundary κ b d t b.n.log2 false) :=
  (copy (t:=t) u).after ((firstPass u.h t).chain
    (arrive u.h (by have := u.h.low;omega) le_rfl false t))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
