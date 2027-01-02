import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTarget
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DrawAddress
import SigabaNeoStd.GPU.PTX.Block.Predicates

/-! # Reading the shared proposal flag and selecting the online path -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape

set_option maxRecDepth 41000
set_option maxHeartbeats 6500000


namespace Plan
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}

def flagCode (s : Shape) (draw : ℕ) :=
  let a := (((extend s.count+extend s.dim)%2^64)*s.n)%2^64
  let b := Digits.aligned (((a <<< 3)%2^64+15)%2^64)
  IntOp.disp (((((((extend s.width*s.n)%2^64) <<< 4)%2^64+draw)%2^64+b)%2^64))

theorem flagCode_eq {s : Shape} {draw : ℕ} (h : s.Valid) (lt : draw+s.drawStatus < 2^64) :
    flagCode s draw = draw+s.drawStatus := by
  have hw : s.width < 2^32 := by have := h.width_le;omega
  have hn : s.n < 2^32 := by have := h.n_le;omega
  have hc : s.width*s.n < 2^64 := by
    have := h.cells_range
    unfold cells at this
    omega
  have e := Digits.flag_eq h lt
  unfold Digits.flagAddress at e
  rw [wide_eq hw hn,extend_eq hn] at e
  unfold flagCode
  rw [extend_eq hw,Nat.mod_eq_of_lt hc]
  exact (congrArg IntOp.disp e).trans (disp_eq lt)

theorem loadFlag (f : Source p heap tape M) (u : p.Id)
    (b : Word.At M 3 p.s.drawStatus 4 y) :
    Load ((p.prog heap).env u) p.common M .generic 4 (flagCode p.s p.addr.draw) y := by
  have lt := f.regions.drawFlag.lt f.placed (by decide) (by decide : 0 < 1)
  have loc := f.regions.drawFlag.generic f.placed f.adm ordinary rfl u.1 u.2 (by decide)
    (by decide : 0 < 1)
  simp only [Nat.mul_zero,Nat.add_zero] at lt loc
  rw [flagCode_eq f.valid.shape lt]
  refine b.load loc ?_
  rintro l ⟨j,hj,rfl⟩
  exact .inr (.inl ⟨p.s.drawStatus+j,by unfold drawBytes;omega,by rw [Nat.zero_add]⟩)

def apAddr (p : Plan) (k : ℕ) := p.addr.draw+p.s.ap+8*p.slot k

theorem apAddr_eq
    (lt : p.apAddr k < 2^64) :
    ((((((p.s.dim*p.s.n)%2^64) <<< 3)%2^64+p.addr.draw)%2^64+8*p.slot k)%2^64) =
      p.apAddr k := by
  unfold apAddr ap coords at lt ⊢
  rw [Nat.mod_eq_of_lt (by omega),Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

def flagged (p : Plan) (k i x y : ℕ) := point 69
  ((76,AluOp.apply (.setp .ne 32 true) [y,0])::(52,0)::(53,1)::(58,p.apAddr k)::
    (63,p.digits)::p.payload k i x)

def ready (p : Plan) (k i x : ℕ) := point 200
  ((52,0)::(53,1)::(58,p.apAddr k)::(63,p.digits)::p.payload k i x)

theorem checkFlag (f : Source p heap tape (p.prog heap).init) (u : p.Id) (hk : k < p.s.n)
    (good : x < p.prime) (b : Word.At (p.prog heap).init 3 p.s.drawStatus 4 y) (i : ℕ) :
    let P := p.prog heap
    Through P u p.common W P.init (p.target k i x) P.init (p.flagged k i x y) := by
  have h := f.valid
  have args := arguments h f.placed f.regions u
  have allow : ∀ l, Word.Param l → p.common l := fun _ l => .inl l
  have pass : geU 64 x p.prime = 0 := by
    rw [geU_eq (good.trans h.prime.2) h.prime.2,decide_eq_false (not_le.mpr good)]
    rfl
  have go : taken (geU 64 x p.prime) = false := by rw [pass];rfl
  have addr := apAddr_eq (p:=p) (k:=k) (f.regions.ap.lt f.placed (by decide) (h.slot_lt hk))
  refine through (C:=gadget_kernel.body)
    (path:=.branch false
        (.block 21 [.load p.s.dim,.vector [p.s.width,p.s.dim],.vector [p.s.count,p.s.digits],
          .load y] .stop)) rfl ?_
  exact path%[congrArg some go,Word.load_param args.dim allow [],4,rfl,Word.vector_param args.dimensions allow [],1,
    rfl,Word.vector_param args.shape allow [],11,loadFlag f u b,1,rfl,rfl,rfl,congrArg some pass,rfl,
    congrArg some addr,kept% 22]

theorem notReady (bad : y ≠ 0) (hy : y < 2^32) (i : ℕ) :
    Through (p.prog heap) u R W M (p.flagged k i x y) M (p.returnPoint k i 0 1) := by
  have go := (nonzero32_eq hy).trans (decide_eq_true bad)
  refine through (C:=gadget_kernel.body)
    (path:=.branch true .stop) rfl ?_
  exact path%[congrArg some go,rfl,rfl,kept% 10]

theorem isReady (i : ℕ) :
    Through (p.prog heap) u R W M (p.flagged k i x 0) M (p.ready k i x) := by
  refine through (C:=gadget_kernel.body)
    (path:=.branch false (.branch true .stop)) rfl ?_
  exact path%[rfl,rfl,rfl,rfl,kept% 25]

end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
