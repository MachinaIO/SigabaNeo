import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormResult
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormFlow

/-! # Updating the maximum and failure code without prescribing an atomic order -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Recovery

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

open Maximum (halt)

def keep (key : ℕ) : SymRegs := [(4,u key),(7,262160)]

def reduced (key k : ℕ) (z : ℤ) :=
  point 348 [(274,lo z),(275,hi z),(266,k),(4,key),(7,262160)]

def atLimit (s : Shape) (key x : ℕ) :=
  point 372 [(375,key+s.bound),(354,x),(353,1),(7,262160),(4,key)]

def posted (key x : ℕ) :=
  point 373 [(354,x),(353,1),(7,262160),(4,key)]

def atStatus (s : Shape) (key : ℕ) :=
  point 400 [(405,key+s.keyStatus)]

variable {s : Shape} {key x : ℕ} {heap : List Alloc} {t : Lanes s} {M : Mem}

theorem wires (hk : key < 2^64) (t : Lanes s) (z : ℤ) :
    point ports.input.pc (unpackRegs
      (Sum.regs ports.early ports.input t.2.val z (keep key))) = treeHead key t.2 z ∧
    point ports.result.pc (unpackRegs
      (Sum.regs ports ports.result t.2.val z (keep key))) = reduced key t.2 z := by
  have ht := toNat_ofNat_lt (show t.2.val < 2^64 by omega)
  have hd := toNat_ofNat_lt hk
  simp only [ports,pair,Ports.early,Sum.regs,keep,pins,unpackRegs,List.map_cons,List.map_nil,
    word_lo,word_hi,ht,hd]
  exact ⟨rfl,rfl⟩

theorem locateLimit (h : s.Valid) (placed : Placed heap) (buf : Key s key heap)
    (arg : Args s key ((prog s key heap).env t) M) (lead : t.2.val = 0) (z : ℤ) :
    Through (prog s key heap) t Word.Param blank M (reduced key t.2 z) M
      (atLimit s key (saturate z)) := by
  have g := (follower t.2.isLt).trans (decide_eq_false (not_not.mpr lead))
  refine through (C:=norm_kernel.body)
    (path:=.block 1 [] (.branch false (.block 22 [.vector [s.count,s.digits],
      .load s.n,.vector [s.width,s.dim],.load s.count,.load s.dim] .stop))) rfl ?_
  exact path%[1,congrArg some g,3,rfl,arg.digits,3,arg.n,3,rfl,arg.dims,1,arg.count,2,arg.dim,
    5,rfl,rfl,congrArg some (boundAddr h placed buf),congrArg some (clip z),rfl,rfl,rfl,True.intro]

theorem report (placed : Placed heap) (buf : Key s key heap)
    (adm : (call s key heap).Admits norm_kernel) (t : Lanes s) (M : Mem) (hx : x < 2^64) :
    Atomic (prog s key heap) t (targets s) Word.Param blank M (atLimit s key x)
      M (posted key x) (x,0) := by
  have low := buf.bound.end_le placed
  have addr := Word.single_bytes
    (buf.bound.generic placed adm ordinary rfl t.1 t.2 (by decide) (by decide : 0 < 1))
  refine Atomic.issueField (Maximum.first (disjoint s)) (v:=x)
    (dest:=376) (ptr:=.disp 375 64 0) (src:=.reg 354) (sp:=.generic)
    rfl (congrArg some (disp_eq (by omega : key+s.bound < 2^64))) rfl hx addr rfl ?_
  intro _
  exact path%[rfl,rfl,rfl,rfl,True.intro]

theorem reject (placed : Placed heap) (buf : Key s key heap)
    (adm : (call s key heap).Admits norm_kernel) (t : Lanes s) (M : Mem) :
    Atomic (prog s key heap) t (targets s) Word.Param blank M (atStatus s key)
      M (point 401 []) (0,3) := by
  have low := buf.status.end_le placed
  have addr := Word.single_bytes
    (buf.status.generic placed adm ordinary rfl t.1 t.2 (by decide) (by decide : 0 < 1))
  refine Atomic.issueField (Maximum.second (disjoint s)) (v:=3)
    (dest:=406) (ptr:=.disp 405 64 0) (src:=.imm 3) (sp:=.generic)
    rfl (congrArg some (disp_eq (by omega : key+s.keyStatus < 2^64))) rfl
    (show 3 < 2^32 by decide) addr rfl ?_
  exact fun _ => trivial

theorem checkStatus (h : s.Valid) (placed : Placed heap) (buf : Key s key heap)
    (adm : (call s key heap).Admits norm_kernel)
    (arg : Args s key ((prog s key heap).env t) M) (hx : x < 2^64) :
    Atomic (prog s key heap) t (targets s) Word.Param blank M (posted key x)
      M (point 401 []) (0,flag s x) := by
  have test := within h hx
  unfold flag
  cases e : permitted s x
  · rw [e] at test
    refine Through.before ?_ (reject placed buf adm t M)
    refine through (C:=norm_kernel.body)
      (path:=.block 6 [.vector [s.scale,s.gap]] (.branch false
        (.block 20 [.vector [s.count,s.digits],.load s.n,.vector [s.width,s.dim],
          .load s.count,.load s.dim] .stop))) rfl ?_
    exact path%[rfl,arg.config,5,congrArg some test,rfl,arg.digits,3,arg.n,3,rfl,arg.dims,
      1,arg.count,2,arg.dim,6,rfl,rfl,congrArg some (statusAddr h placed buf),True.intro]
  · rw [e] at test
    refine Through.atomic (through (C:=norm_kernel.body)
      (path:=.block 6 [.vector [s.scale,s.gap]] (.branch true .stop)) rfl ?_)
    exact path%[rfl,arg.config,5,congrArg some test,rfl,rfl,True.intro]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
