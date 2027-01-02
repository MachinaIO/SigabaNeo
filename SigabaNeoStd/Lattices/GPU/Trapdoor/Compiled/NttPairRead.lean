import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttPosition
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttCopyWrite

/-! # Loading the two coefficients of a butterfly -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform SigabaNeo.Lattices.NTT

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}


namespace Frame
variable (b : Plan) (d : Job) (t : b.Lanes) (j i : ℕ)

def pairInv := point 186
  ((127,i%b.gap j)::(132,b.pairPtr t.1 j i false)::(133,test b.w)::(134,d.value b j i false)::
    (138,b.pairPtr t.1 j i true)::(139,d.value b j i true)::(126,i)::common b d t (2^j))

def pairFwd := point 288
  ((197,i%b.gap j)::(202,b.pairPtr t.1 j i false)::(203,test b.w)::(204,d.value b j i false)::
    (208,b.pairPtr t.1 j i true)::(209,d.value b j i true)::(196,i)::common b d t (2^j))

end Frame

local macro "read_pair" u:ident hj:ident hi:ident b:ident d:ident t:ident j:ident i:ident : tactic =>
  `(tactic| (
    have h := ($u).valid
    have rem := exact_rem 32 $i (h.split $hj).pos (h.gap32 $hj)
    have a := ($u).locate $hj $hi (first_eq h $hj $hi)
    have z := ($u).locate $hj $hi (other_eq h $hj $hi)
    have l := a.trans_lt (($u).dst_lt ((h.split $hj).inside $hi false))
    have r := z.trans_lt (($u).dst_lt ((h.split $hj).inside $hi true))
    have p := (disp_eq l).trans a
    have q := (disp_eq r).trans z
    have x := ($u).read (t:=$t) ((h.split $hj).inside $hi false) $j
      (R:=($d).pairRead $b $j $i) (fun _ x => .inr ⟨false,x⟩)
    have y := ($u).read (t:=$t) ((h.split $hj).inside $hi true) $j
      (R:=($d).pairRead $b $j $i) (fun _ x => .inr ⟨true,x⟩)
    by_cases small : ($b).w = 4
    · have g := takesFour h small
      refine through (C:=transform_kernel.body)
        (path:=.block 7 [] (.branch true (.block 1 [.load (($d).value $b $j $i false)]
          (.branch true (.block 4 [] (.branch true (.block 1 [.load (($d).value $b $j $i true)]
            (.branch true .stop)))))))) rfl ?_
      exact path%[rem,6,congrArg some g,loadEq x small p,rfl,4,congrArg some g,
        loadEq y small q,rfl,rfl,rfl,congrArg some (rem_eq h $hj $hi),congrArg some a,
        rfl,rfl,congrArg some z,kept% 23]
    · have g := takesEight h small
      have wide := h.width.resolve_left small
      refine through (C:=transform_kernel.body)
        (path:=.block 7 [] (.branch false (.branch true
          (.block 5 [.load (($d).value $b $j $i false)] (.branch false (.branch true
            (.block 1 [.load (($d).value $b $j $i true)] .stop))))))) rfl ?_
      exact path%[rem,6,congrArg some g,rfl,loadEq x wide p,4,congrArg some g,rfl,
        loadEq y wide q,rfl,rfl,congrArg some (rem_eq h $hj $hi),congrArg some a,
        rfl,rfl,congrArg some z,kept% 23]))

theorem pairInvRead (u : Setup b d heap t.1) (hj : j < b.n.log2) (hi : i < b.n/2) :
    let M := d.stageAt b heap j
    Through (b.prog heap) t (d.pairRead b j i) blank M (Frame.invPass b d t (2^j) i) M
      (Frame.pairInv b d t j i) := by
  read_pair u hj hi b d t j i

theorem pairFwdRead (u : Setup b d heap t.1) (hj : j < b.n.log2) (hi : i < b.n/2) :
    let M := d.stageAt b heap j
    Through (b.prog heap) t (d.pairRead b j i) blank M (Frame.fwdPass b d t (2^j) i) M
      (Frame.pairFwd b d t j i) := by
  read_pair u hj hi b d t j i


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
