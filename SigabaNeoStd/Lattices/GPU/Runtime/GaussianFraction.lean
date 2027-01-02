import SigabaNeoStd.Lattices.GPU.Runtime.GaussianQuotient
import SigabaNeoStd.Lattices.GPU.Runtime.GaussianOne

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 8100000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

open IntOp
variable {z on : Bool}

/-! Exact binary comparison with a fraction. Equal prefixes advance the
remainder. On tape exhaustion the flag is retained even at a mismatch. -/
def fracHead (v : Input) (L : PtxHeapLayout 0 1) (i j a x : ℕ) (z : Bool)
    (n y : ℕ) (c : Cursor) (on : Bool) :=
  point 891 ([(577,(limbs y).1),(578,(limbs y).2),(533,on.toNat),(136,c.left v.words)] ++
    tapeRegs v L i c ++ [(531,n)] ++ savedRegs v L i j (some (.frac a x z)))

def fracEnd (v : Input) (L : PtxHeapLayout 0 1) (i j a x : ℕ) (z : Bool) (n : ℕ) (r : Draw) :=
  point 956 ([(576,r.value),(533,r.ok.toNat),(136,r.cur.left v.words)] ++ tapeRegs v L i r.cur ++
    [(531,n)] ++ savedRegs v L i j (some (.frac a x z)))

theorem denLimit (h : Valid v) : v.denom < D := h.denom.2.trans_lt (by decide)

theorem fracStop (b : y < D) (on : Bool) :
    IntOp.taken (either (dead on.toNat) (AluOp.apply (.setp .eq 64 true)
      [join (limbs y).1 (limbs y).2,0])) = (!on || decide (y=0)) := by
  rw [pair_zero b,dead_eq,either_eq,taken_bit]

theorem fracCmp (h : Valid v) (b : y < v.denom) (l : r.value < B) :
    let u := pairTest .ge (limbs (2*y)) (limbs v.denom)
    let f := decide (v.denom ≤ 2*y)
    IntOp.taken (AluOp.apply (.setp .eq 64 true) [r.value,asWord u]) =
      decide (r.value = f.toNat) ∧ asShort u = f.toNat := by
  have t : 2*y < D := by have := h.denom.2;omega
  dsimp only
  rw [pair_ge t (denLimit h),word_mask,eq64 l (bool_lt _),taken_bit,short_mask]
  exact ⟨rfl,rfl⟩

theorem fractionRun (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (access : Accesses P.init M R) (j a x : ℕ) (z : Bool) (n : ℕ)
    (ok : c.Valid v.words) (b : y < v.denom) (fuel : (if on then v.budget c+1 else 0) < f) :
    Through P t R W M (fracHead v L i j a x z n y c on) M
      (fracEnd v L i j a x z n (v.fraction i y c on f)) := by
  induction f generalizing c y on with
  | zero => omega
  | succ f ih =>
    have cmp := fracStop (b.trans (denLimit h)) on
    rw [Input.fraction];split
    · rename_i stop
      have take := congrArg some (cmp.trans stop)
      refine through (path:=.block 6 [] (.branch true .stop)) (d.code t) ?_
      exact path%[6,take,rfl,rfl,kept% 39]
    rename_i go
    have take := congrArg some (cmp.trans (Bool.eq_false_iff.mpr go))
    have onEq : on = true := by cases on <;> simp_all
    subst on
    rw [ite_eq_left rfl] at fuel
    have small := b.trans_le h.denom.2
    have lo := congrArg some (congrArg Prod.fst (dbl_eq small))
    have high := congrArg some (congrArg Prod.snd (dbl_eq small))
    have start : Through P t R W M (fracHead v L i j a x z n y c true) M
        (oneStart v L i j (.frac a x z n (2*y)) c true) := by
      refine through (path:=.block 6 [] (.branch false (.block 4 [] .stop))) (d.code t) ?_
      exact path%[6,take,4,rfl,rfl,rfl,rfl,rfl,rfl,rfl,lo,high,kept% 33]
    refine (start.chain (oneRun h d hi access j _ ok true)).chain ?_
    have spent := read_spent v i ok (by decide : 0 < 1) (by decide)
    have twice : 2*y < D := by omega
    have l := ((read_ok v i ok (by decide : 1 ≤ 64)).2.2.2.2).trans (by decide : 2^1 < B)
    obtain ⟨cmpBit,value⟩ := fracCmp h b (r:=v.read i c 1) l
    simp only [oneEnd,Bool.true_and]
    split
    · rename_i eq
      have sameBit := congrArg some (cmpBit.trans (decide_eq_true eq))
      have sub := corrDiff_eq twice (denLimit h)
      have lo := congrArg some (congrArg Prod.fst sub)
      have high := congrArg some (congrArg Prod.snd sub)
      have small : (if decide (v.denom ≤ 2*y) then 2*y-v.denom else 2*y) < v.denom := by
        simp only [decide_eq_true_eq];split <;> omega
      refine Through.chain ?_ (ih spent.valid small (by
        split
        · have := spent.strict ‹_›;omega
        · omega))
      refine through (path:=.block 27 [] (.branch true .stop)) (d.code t) ?_
      exact path%[27,sameBit,rfl,rfl,lo,high,kept% 38]
    · rename_i ne
      have sameBit := congrArg some (cmpBit.trans (decide_eq_false ne))
      refine through (path:=.block 27 [] (.branch false (.block 4 [] .stop))) (d.code t) ?_
      exact path%[27,sameBit,4,rfl,rfl,congrArg some value,kept% 38]

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
