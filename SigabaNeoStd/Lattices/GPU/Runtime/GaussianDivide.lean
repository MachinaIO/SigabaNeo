import SigabaNeoStd.Lattices.GPU.Runtime.GaussianOutside
import SigabaNeoStd.Lattices.GPU.Runtime.GaussianQuotient

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 9900000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

open IntOp

/-! The fast path performs the dyadic shift before squaring exactly
when the shifted word fits. The other path shifts the quotient later. -/
def canScale (x n : ℕ) := both (ltU 32 n 64) (geU 64 (shr (B-1) n) x)

def squarePair (x n : ℕ) : Pair :=
  let u := scaled x n
  let f := canScale x n
  (IntOp.choose (low u u) (low x x) f,
    IntOp.choose (DoubleWord.high u u) (DoubleWord.high x x) f)

theorem canScale_eq (h : Valid v) (hx : x < B) :
    canScale x (cvt v.precision) = bit (v.fits x) := by
  rw [canScale,cvt_eq h.prec,ltU_eq h.prec (by decide),Input.fits]
  by_cases small : v.precision < 64
  · rw [shr_eq (by decide) small.le,geU_eq ((Nat.div_le_self ..).trans_lt (by decide)) hx,both_eq]
  · have lt : shr (B-1) v.precision < B := by
      change ((B-1)%B) >>> Nat.min (v.precision%2^32) 64 < B
      rw [Nat.shiftRight_eq_div_pow]
      exact (Nat.div_le_self ..).trans_lt (Nat.mod_lt _ (by decide))
    rw [geU_eq lt hx,both_eq,decide_eq_false small]
    rfl

theorem squarePair_eq (h : Valid v) (hx : x < B) :
    squarePair x (cvt v.precision) = limbs (v.square x) ∧ v.square x < D := by
  rw [squarePair,canScale_eq h hx,choose_eq,choose_eq,Input.square]
  split
  · rename_i fit
    simp only [Input.fits,Bool.and_eq_true,decide_eq_true_eq] at fit
    have l : x*2^v.precision < B :=
      ((Nat.le_div_iff_mul_le (by positivity)).mp fit.2).trans_lt (by decide)
    rw [cvt_eq h.prec,scaled_eq fit.1.le,Nat.mod_eq_of_lt l]
    exact ⟨mul_eq l l,prod_lt l l⟩
  · exact ⟨mul_eq hx hx,prod_lt hx hx⟩

def divisionRegs (v : Input) (L : PtxHeapLayout 0 1) (i j k x : ℕ) (z : Bool) (c : Cursor) :=
  [(275,v.precision),(285,bit (v.fits x))] ++ checkRegs v L i j k x z c true

def squareRegs (v : Input) (x : ℕ) : Bindings :=
  [(287,(limbs (v.square x)).1),(286,(limbs (v.square x)).2)]

def estimateRegs (v : Input) (x : ℕ) : Bindings :=
  let q := limbs (Barrett.quotient (v.square x) v.denom)
  [(322,q.1),(326,q.2)]

def ratioRegs (r : Ratio) : Bindings :=
  [(354,(limbs r.whole).1),(358,(limbs r.whole).2),(364,(limbs r.rem).1),(368,(limbs r.rem).2)]

def divided (v : Input) (L : PtxHeapLayout 0 1) (i j k x : ℕ) (z : Bool) (c : Cursor) :=
  point 546 (ratioRegs (.quotient (v.square x) v.denom) ++ divisionRegs v L i j k x z c)

theorem divideRun (h : Valid v) (d : Device v.call P L code) (access : Accesses P.init M R)
    (i j k : ℕ) (hx : x < B) (z : Bool) (c : Cursor) :
    Through P t R W M (ratioStart v L i j k x z c) M (divided v L i j k x z c) := by
  obtain ⟨eq,l⟩ := squarePair_eq h hx
  let tail := divisionRegs v L i j k x z c
  let baseRegs := squareRegs v x ++ tail
  let q := Barrett.quotient (v.square x) v.denom
  let rem := limbs (v.square x-q*v.denom)
  refine Through.chain (N:=M) (z:=point 440 baseRegs) ?_ ?_
  · have lo := congrArg some (congrArg Prod.fst eq)
    have high := congrArg some (congrArg Prod.snd eq)
    have prec := congrArg some (cvt_eq h.prec)
    have shift := congrArg some (canScale_eq h hx)
    refine through (path:=.block 13 [] .stop) (d.code t) ?_
    exact path%[13,rfl,rfl,lo,high,prec,shift,kept% 35]
  refine Through.chain (N:=M) (z:=point 493 (estimateRegs v x ++ baseRegs)) ?_ ?_
  · have u := source (d.io t) access
    have args : v.call.params = v.s.params v.args := rfl
    have m0 := u.fixed (j:=8) args rfl (lo_lt (Barrett.reciprocal v.denom))
    have m1 := u.fixed (j:=9) args rfl (hi_lt (Reciprocal.reciprocal_lt v.denom))
    have est := Wide.estimated l v.denom
    have lo := congrArg some (congrArg Prod.fst est)
    have high := congrArg some (congrArg Prod.snd est)
    refine through (path:=.block 53 [.load ((Wide.mu v.denom).2),.load ((Wide.mu v.denom).1)]
      .stop) (d.code t) ?_
    exact path%[m1,2,m0,49,rfl,rfl,lo,high,kept% 39]
  refine Through.chain (N:=M)
    (z:=point 511 ([(336,rem.1),(340,rem.2)] ++ estimateRegs v x ++ tail)) ?_ ?_
  · have e := estimatedDiff l h.denom.1
    have lo := congrArg some (congrArg Prod.fst e)
    have high := congrArg some (congrArg Prod.snd e)
    refine through (path:=.block 18 [] .stop) (d.code t) ?_
    exact path%[18,rfl,rfl,lo,high,kept% 39]
  obtain ⟨quo,remain⟩ := quotient_eq l h.denom.1 (h.denom.2.trans_lt (by decide))
  have q0 := congrArg some (congrArg Prod.fst quo)
  have q1 := congrArg some (congrArg Prod.snd quo)
  have r0 := congrArg some (congrArg Prod.fst remain)
  have r1 := congrArg some (congrArg Prod.snd remain)
  refine through (path:=.block 35 [] .stop) (d.code t) ?_
  exact path%[35,rfl,rfl,q0,q1,r0,r1,kept% 37]

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
