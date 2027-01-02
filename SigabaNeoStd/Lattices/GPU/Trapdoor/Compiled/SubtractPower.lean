import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Power
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeSubtract

/-! Executing the binary exponentiation loop of the `subtract_kernel` entry. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Subtract.Exponent

open PtxSym PtxSym.Block PtxSym.Block.Scalar Lachesis Lachesis.Front
open PtxSym.Block.Scalar.DoubleWord Power

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

variable {T : Type} {P : Machine T} {t : T} {R W : Loc → Prop} {M : Mem}
variable (mu : Pair) (p dst i test col : ℕ)

private def saved : Bindings :=
  [(4,p),(7,mu.1),(10,dst),(11,mu.2),(17,i),(18,262160),(25,test),(26,col)]

def top (d b r : ℕ) :=
  point 54 ((48,d)::(39,b)::(40,r)::saved mu p dst i test col)

private def middle (d b r : ℕ) :=
  point 134 ((48,d)::(39,b)::(40,r)::saved mu p dst i test col)

private def branch (d b r : ℕ) :=
  let test' := AluOp.apply (.setp .ne 64 true) [d,0]
  point 214 ((173,test')::(48,d)::(39,b)::(40,r)::saved mu p dst i test col)

def out (r : ℕ) :=
  point 215 [(40,r),(4,p),(10,dst),(17,i),(18,262160),(25,test),(26,col)]

variable (code : (P.env t).code = subtract_kernel.body)
include code

private theorem unit (d b r : ℕ) (even : d%2 = 0) :
    Through P t R W M (top mu p dst i test col d b r) M (middle mu p dst i test col d b r) := by
  have g := (evenTest_eq d).trans (decide_eq_true even)
  refine through (path:=.block 5 [] (.branch true .stop)) code ?_
  exact path%[5,congrArg some g,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

private theorem times (d b r : ℕ) (odd : d%2 ≠ 0) :
    Through P t R W M (top mu p dst i test col d b r) M
      (middle mu p dst i test col d b (Reciprocal.multiply mu p r b)) := by
  have g := (evenTest_eq d).trans (decide_eq_false odd)
  refine through (path:=.block 5 [] (.branch false (.block 74 [] .stop))) code ?_
  exact path%[5,congrArg some g,74,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

private theorem squareStep (d b r : ℕ) :
    Through P t R W M (middle mu p dst i test col d b r) M
      (branch mu p dst i test col (half d) (Reciprocal.squared mu p b) r) := by
  refine through (path:=.block 80 [] .stop) code ?_
  exact path%[80,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

private theorem jumpStep (d b r : ℕ) (hd : d < base) :
    Through P t R W M (branch mu p dst i test col d b r) M
      (if d = 0 then out p dst i test col r else top mu p dst i test col d b r) := by
  by_cases last : d = 0
  · have g := (more_eq hd).trans (decide_eq_false (not_not.mpr last))
    rw [ite_eq_left last]
    refine through (path:=.branch false .stop) code ?_
    exact path%[congrArg some g,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
  · have g := (more_eq hd).trans (decide_eq_true last)
    rw [ite_eq_right last]
    refine through (path:=.branch true .stop) code ?_
    exact path%[congrArg some g,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

theorem run {k a : ℕ} (hp : 1 < p) (lim : p < base)
    (pos : 0 < k) (hk : k < base) (ha : a < p) :
    let m := limbs (Barrett.reciprocal p)
    Through P t R W M (top m p dst i test col k a 1) M (out p dst i test col (a^k%p)) := by
  let m := limbs (Barrett.reciprocal p)
  rw [← Power.start]
  refine Power.loop hp lim (top m p dst i test col) (middle m p dst i test col) (out p dst i test col)
    ?_ ?_ pos hk ha hp
  · intro d b r hb hr
    by_cases he : d%2 = 0
    · rw [Power.next,ite_eq_left he]
      exact unit _ _ _ _ _ _ code _ _ _ he
    · rw [Power.next,ite_eq_right he,← Reciprocal.multiply_eq (hr.trans lim) (hb.trans lim) (by omega) lim]
      exact times _ _ _ _ _ _ code _ _ _ he
  · intro d b r hd hb
    apply (squareStep m p dst i test col code d b r).chain
    rw [half_eq hd,Reciprocal.squared_eq (hb.trans lim) (by omega) lim]
    exact jumpStep _ _ _ _ _ _ code _ _ _ ((Nat.div_le_self ..).trans_lt hd)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Subtract.Exponent
