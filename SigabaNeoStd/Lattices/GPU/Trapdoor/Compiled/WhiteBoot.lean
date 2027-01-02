import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteArguments
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffPack
import SigabaNeoStd.GPU.PTX.Block.Conditions

/-! # Linear thread numbers and inactive warps at the grid boundary -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Warp64

set_option maxRecDepth 24576
set_option maxHeartbeats 4200000


namespace Plan

def hardware {p : Plan} (u : p.Id) : Bindings :=
  let d := Linear.dims p.s.coords
  let c := pos d u.1.val
  [(0,u.2.val%64),(1,c.2.2),(2,d.2.1),(3,c.2.1),(4,d.1),(5,c.1),(6,64)]

def frame (p : Plan) (k : ℕ) (u : p.Id) : Bindings :=
  (10,p.draw)::(11,p.coins)::(13,lane u)::(31,k)::(32,k*128)::(33,262288)::
  (34,p.s.sampling.whiteRounds)::(37,p.s.coords)::hardware u

def header (p : Plan) (k : ℕ) (u : p.Id) :=
  point 32 ((38,geU 64 (k*128) p.s.coords)::p.frame k u)

variable {p : Plan} {heap : List Alloc} {R W : WriteSet} {k : ℕ} {u : p.Id}

theorem lane_word (u : p.Id) :
    AluOp.apply (.and 32) [u.2.val%64,31] = lane u := by
  have h : u.2.val < 64 := u.2.isLt
  change ((u.2.val%64) &&& (2^5-1))%2^32 = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt h]
  unfold lane
  omega

theorem thread_number (h : p.s.Valid) (u : p.Id) :
    Linear.atWidth (Linear.dims p.s.coords) u.1 u.2 64 = index u :=
  Linear.arithmetic (Launch.linearGrid_ok h.coords_range) u.1.isLt u.2.isLt (by decide)
    (p.fullIndex h u).1

theorem warp_number (h : p.s.Valid) (hu : members k u) :
    AluOp.apply (.shr 64 false) [Linear.atWidth (Linear.dims p.s.coords) u.1 u.2 64,5] = k := by
  rw [thread_number h, Cutoff.shr_apply (p.fullIndex h u).1 (by decide)]
  exact hu

theorem warp_scale (h : p.s.Valid) (hu : members k u) :
    AluOp.apply (.shl 64) [k,7] = k*128 := by
  obtain rfl : Warp64.row u = k := hu
  change (Warp64.row u <<< 7)%2^64 = _
  rw [Nat.shiftLeft_eq,Nat.mod_eq_of_lt (p.fullIndex h u).2]

theorem boot (h : p.s.Valid) (hu : members k u)
    (allow : ∀ l, Word.Param l → R l)
    (a : Parameters p ((p.prog heap).env u) (p.prog heap).init) :
    let P := p.prog heap
    Through P u R W P.init (P.env u).start P.init (p.header k u) := by
  have wide := (wide_eq (show p.s.n < 2^32 by have := h.n_le; omega) h.dim).trans
    (Nat.mul_comm p.s.n p.s.dim)
  have rowN := warp_number h hu
  have shift := (congrArg (fun j => AluOp.apply (.shl 64) [j,7]) rowN).trans (warp_scale h hu)
  have gate := congrArg₂ (geU 64) shift wide
  refine through (C:=white_kernel.body)
    (path:=.block 32 [.load p.coins,.load p.draw,.load p.s.sampling.whiteRounds,
      .load p.s.dim,.load p.s.n] .stop) rfl ?_
  exact path%[1,Word.load_param a.coins allow [],Word.load_param a.draw allow [],24,
    Word.load_param a.rounds allow [],Word.load_param a.dim allow [],Word.load_param a.n allow [],
    2,rfl,rfl,congrArg some gate,rfl,rfl,congrArg some (lane_word u),congrArg some rowN,
    congrArg some shift,rfl,rfl,congrArg some wide,kept% 7]

theorem branch (h : p.s.Valid) (hu : members k u) :
    taken (geU 64 (k*128) p.s.coords) = decide (p.s.coords ≤ k*128) := by
  obtain rfl : Warp64.row u = k := hu
  exact ge (p.fullIndex h u).2 (by have := h.coords_range; omega)

theorem outside (h : p.s.Valid) (hu : members k u) (out : p.s.coords ≤ k*128) :
    let P := p.prog heap
    Through P u R W P.init (p.header k u) P.init (point 2684 []) := by
  have go := (branch h hu).trans (decide_eq_true out)
  refine through (C:=white_kernel.body) (path:=.branch true .stop) rfl ?_
  exact path%[congrArg some go,rfl,rfl,True.intro]

end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
