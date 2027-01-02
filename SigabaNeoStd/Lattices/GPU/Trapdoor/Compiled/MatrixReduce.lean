import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixFrame
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixMemory

/-! # The two paths through wide reduction at a batch boundary and at loop exit -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform DoubleWord

set_option maxRecDepth 16384
set_option maxHeartbeats 6500000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k p : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}

variable {s w n : ℕ}

namespace Frame
variable (b : Plan) (d : Job) (t : b.Lanes) (j s w : ℕ)
def retained : Bindings := (268,j)::(63,s)::strides b d t
def pending (pc : ℕ) := point pc ((64,w%base)::(65,w/base)::retained b d t j s)
def reduced := point 588 ((64,w%d.p)::retained b d t j s)
def exiting := point 595 ((64,w%base)::(65,w/base)::prime b d t)
end Frame

/-- The low word fits already or is reduced by a 32- or 64-bit remainder.
Otherwise the compiler has inlined the full reciprocal reduction. -/
local macro "wide_mod" u:ident hw:ident t:ident d:ident w:ident extra:num count:num : tactic =>
  `(tactic| (
    have a := ($u).first (t:=$t)
    have hp := ($u).layout.pos
    have bound := ($u).bound
    have gt := Power.stop_eq (hi_lt $hw)
    by_cases small : $w/base = 0
    · have low : $w < base := by unfold base at small ⊢; omega
      have eq := Nat.mod_eq_of_lt low
      have cmp : taken (AluOp.apply (.setp .gt 64 false) [($d).p,$w%base]) =
          decide ($w < ($d).p) := by rw [eq,gtU_eq bound low,taken_bit]
      by_cases ok : $w < ($d).p
      · have value := eq.trans (Nat.mod_eq_of_lt ok).symm
        refine through (C:=raw_matrix_mul_kernel.body)
          (path:=.block 1 [] (.branch true (.block $extra [] (.branch true .stop)))) rfl ?_
        exact path%[1,congrArg some (gt.trans (decide_eq_true small)),$extra,
          congrArg some (cmp.trans (decide_eq_true ok)),rfl,rfl,congrArg some value,kept% $count]
      · have g := narrow_test (lo_lt $w) bound
        by_cases short : $w%base < 2^32 ∧ ($d).p < 2^32
        · have v := (rem32_eq short.1 short.2).trans (congrArg (· % ($d).p) eq)
          refine through (C:=raw_matrix_mul_kernel.body)
            (path:=.block 1 [] (.branch true (.block $extra [] (.branch false
              (.block 3 [] (.branch true (.block 4 [] .stop))))))) rfl ?_
          exact path%[1,congrArg some (gt.trans (decide_eq_true small)),$extra,
            congrArg some (cmp.trans (decide_eq_false ok)),3,
            congrArg some (g.trans (decide_eq_true short)),2,exact_rem32 _ hp short.2,1,
            rfl,rfl,congrArg some v,kept% $count]
        · have v := (remU_eq (lo_lt $w) bound).trans (congrArg (· % ($d).p) eq)
          refine through (C:=raw_matrix_mul_kernel.body)
            (path:=.block 1 [] (.branch true (.block $extra [] (.branch false
              (.block 3 [] (.branch false (.block 1 [] (.branch true .stop)))))))) rfl ?_
          exact path%[1,congrArg some (gt.trans (decide_eq_true small)),$extra,
            congrArg some (cmp.trans (decide_eq_false ok)),3,
            congrArg some (g.trans (decide_eq_false short)),exact_rem 64 _ hp bound,
            rfl,rfl,rfl,congrArg some v,kept% $count]
    · let mu := limbs (Barrett.reciprocal ($d).p)
      refine through (C:=raw_matrix_mul_kernel.body)
        (path:=.block 1 [] (.branch false (.block 74 [.load mu.2,.load mu.1]
          (.branch true .stop)))) rfl ?_
      exact path%[1,congrArg some (gt.trans (decide_eq_false small)),
        useParam a.hi Job.allow (($u).recip 8 (by decide)),2,
        useParam a.lo Job.allow (($u).recip 0 (by decide)),70,rfl,rfl,rfl,
        congrArg some (Reciprocal.reduce_eq $hw hp bound),kept% $count]))

theorem reduction (u : Setup b d heap t.1) (hw : w < base*base) :
    let P := b.prog heap
    Through P t (d.input b t.1) blank P.init (Frame.pending b d t j s w 418)
      P.init (Frame.reduced b d t j s w) := by
  wide_mod u hw t d w 1 29

theorem finalReduction (u : Setup b d heap t.1) (hw : w < base*base) :
    let P := b.prog heap
    Through P t (d.input b t.1) blank P.init (Frame.exiting b d t w)
      P.init (Frame.sum b d t (w%d.p)) := by
  wide_mod u hw t d w 2 9

theorem batch_lt (p : ℕ) : Dot.batch p < base := (batch_le p).trans_lt (by decide)

theorem flush (u : Setup b d heap t.1) (hw : w < base*base) :
    let P := b.prog heap
    Through P t (d.input b t.1) blank P.init (Frame.flush b d t s w)
      P.init (Frame.sum b d t (Dot.flush d.p (Dot.batch d.p) (s,w))) := by
  have g := Power.stop_eq (batch_lt d.p)
  by_cases eq : Dot.batch d.p = 0
  · rw [Dot.flush,ite_eq_right (not_not.mpr eq)]
    refine through (C:=raw_matrix_mul_kernel.body) (path:=.block 1 [] (.branch true .stop)) rfl ?_
    exact path%[1,congrArg some (g.trans (decide_eq_true eq)),rfl,rfl,kept% 10]
  · have lim := Nat.mod_lt w u.layout.pos
    rw [Dot.flush,ite_eq_left eq,Dot.wideMod_eq u.layout.pos hw,
      Nat.mod_eq_of_lt (lim.trans u.bound)]
    refine Through.chain ?_ (finalReduction u hw)
    refine through (C:=raw_matrix_mul_kernel.body) (path:=.block 1 [] (.branch false .stop)) rfl ?_
    exact path%[1,congrArg some (g.trans (decide_eq_false eq)),rfl,rfl,kept% 13]


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
