import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Words
import SigabaNeoStd.GPU.PTX.Block.DoubleWord
import SigabaNeoStd.GPU.PTX.Block.Conditions

/-! # The short and full-width paths of a twiddle multiplication -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000


local notation "B" => (2^64 : ℕ)
local notation "L" => (2^32 : ℕ)

def correct (w r p : ℕ) :=
  AluOp.apply (.sub w) [r,choose 0 p (ltU w r p)]

def single (w a x sh p : ℕ) :=
  let q := AluOp.apply (.mulHi w false) [a,sh]
  let r := AluOp.apply (.sub w)
    [AluOp.apply (.mulLo w) [x,a], AluOp.apply (.mulLo w) [q,p]]
  correct w r p

def shift (x : ℕ) := narrow ((x%2^64) >>> 32)

def fast (a x sh p : ℕ) :=
  extend (single 32 (narrow a) (narrow x) (shift sh) (narrow p))

def wideResult (v : DoubleWord.Pair) (p : ℕ) :=
  let eq := AluOp.apply (.setp .eq 64 true) [v.2,0]
  let take := both eq (ltU 64 v.1 p)
  DoubleWord.minus v.1 (choose 0 p take)

def full (a x sh p : ℕ) :=
  let q := DoubleWord.high a sh
  wideResult (DoubleWord.diff (DoubleWord.mul x a) (DoubleWord.mul q p)) p

variable {a b x sh p r w : ℕ}

theorem correct_eq (hr : r < 2^w) (hp : p < 2^w) :
    correct w r p = (if p ≤ r then r-p else r)%2^w := by
  rw [correct,ltU_eq hr hp,choose_eq]
  simp only [decide_eq_true_eq]
  split
  · rename_i h
    rw [wrap_sub _ _ (by omega),ite_eq_right (by omega),Nat.sub_zero,Nat.add_mod_right]
  · rename_i h
    rw [wrap_sub _ _ (by omega),ite_eq_left (by omega),
      show r+2^w-p = r-p+2^w by omega,Nat.add_mod_right]

theorem single_eq (ha : a < 2^w) (hs : sh < 2^w) (hp : p < 2^w) (x : ℕ) :
    single w a x sh p = shoupWord (2^w) (2^w) p a x sh := by
  dsimp only [single]
  rw [mulHi_eq ha hs]
  let z := a*sh/2^w*p
  change correct w (AluOp.apply (.sub w) [x*a%2^w,z%2^w]) p = _
  have pos : 0 < 2^w := by positivity
  rw [Nat.mul_comm x,wrap_sub _ _ ((Nat.mod_lt z pos).le.trans (Nat.le_add_left ..)),
      correct_eq (Nat.mod_lt _ pos) hp]
  rfl

theorem shift_eq (hs : sh < B) : shift sh = sh/L := by
  rw [shift,Nat.mod_eq_of_lt hs,Nat.shiftRight_eq_div_pow,narrow_eq (by omega)]

theorem fast_eq (ha : a < L) (hx : x < B) (hs : sh < B) (hp : p < L) :
    fast a x sh p = shoupWord L L p a x (sh/L) := by
  rw [fast,narrow_eq ha,narrow_eq hp,shift_eq hs,single_eq ha (by omega) hp]
  have eq : a*narrow x%L = a*x%L := by
    rw [narrow,Nat.mod_eq_of_lt hx,Nat.mul_mod_mod]
  have lim : shoupWord L L p a (narrow x) (sh/L) < L := Nat.mod_lt _ (by decide)
  rw [extend_eq lim]
  simp only [shoupWord,eq]

theorem wideResult_eq (hr : r < B*B) (hp : p < B) :
    wideResult (DoubleWord.limbs r) p = (if p ≤ r then r-p else r)%B := by
  have hl : r%B < B := Nat.mod_lt _ (by decide)
  have hh : r/B < B := DoubleWord.hi_lt hr
  have eq : AluOp.apply (.setp .eq 64 true) [r/B,0] = bit (decide (r/B=0)) := by
    change bit (Cmp.eq.on 64 true _ _) = _
    congr 1
    rw [Bool.eq_iff_iff,signed64 hh (by decide),decide_eq_true_eq]
  dsimp only [wideResult,DoubleWord.limbs]
  rw [eq,ltU_eq hl hp,both_eq,choose_eq]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split_ifs <;> rw [DoubleWord.minus_eq _ _ (by unfold DoubleWord.base; omega)] <;>
    unfold DoubleWord.base <;> omega

theorem full_eq (ha : a < B) (hx : x < B) (hs : sh < B) (hp : p < B) :
    full a x sh p = shoupWord B (B*B) p a x sh := by
  have hq : a*sh/B < B := DoubleWord.hi_lt (DoubleWord.prod_lt ha hs)
  have h₁ := DoubleWord.prod_lt ha hx
  have h₂ := DoubleWord.prod_lt hq hp
  dsimp only [full]
  rw [DoubleWord.high_eq ha hs,DoubleWord.mul_eq hx ha,DoubleWord.mul_eq hq hp,
    Nat.mul_comm x,DoubleWord.diff_wrap h₁ h₂,wideResult_eq (Nat.mod_lt _ (by decide)) hp]
  simp only [shoupWord,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
