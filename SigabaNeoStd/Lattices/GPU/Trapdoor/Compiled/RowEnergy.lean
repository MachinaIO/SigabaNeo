import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Product128
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ShapeFields

/-! # Signed two-register sums and the row-size decision -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideOp

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open DoubleWord

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

def limbsOf (x : ℤ) : Pair := (Sum.lo x,Sum.hi x)

def total (x y : Pair) : Pair :=
  let z := add (up x.1) (up y.1)
  (down z,down (add (up x.2) (add (up y.2) (carry z base))))

theorem total_eq (x y : ℤ) : total (limbsOf x) (limbsOf y) = limbsOf (x+y) := by
  have bound : Sum.lo x+Sum.lo y < 2^128 := by
    have := Sum.lo_lt x
    have := Sum.lo_lt y
    omega
  simp only [total,limbsOf,up_eq (Sum.lo_lt _),up_eq (Sum.hi_lt _),add_eq bound,
    carry_eq bound (by decide : base < 2^128),down_eq]
  unfold Sum.lo Sum.hi base
  simp only [DoubleWord.add,AluOp.apply]
  split <;> exact Prod.ext (by omega) (by omega)

def energy (s : Shape) (n : ℕ) :=
  let r := IntOp.wide s.sampling.radius s.sampling.radius
  let a := timesWord (mul r n) (extend s.m)
  total a (1,0)

variable {s : Shape}

theorem energy_limit (h : s.Valid) : s.energy < 2^96 := by
  have a := Nat.mul_lt_mul_of_lt_of_lt h.sampling.radius h.sampling.radius
  have b := Nat.mul_lt_mul_of_lt_of_lt a h.m_range.2
  have q := Nat.mul_lt_mul_of_lt_of_lt b (show s.n < 2^32 by have := h.n_le; omega)
  unfold Shape.energy
  rw [sq]
  omega

theorem energy_eq (h : s.Valid) : energy s s.n = limbs (s.energy+1) := by
  have r : s.sampling.radius < 2^32 := by have := h.sampling.radius; omega
  have n : s.n < base := by unfold base; have := h.n_le; omega
  have m : s.m < base := h.m_range.2.trans (by decide)
  have rr : s.sampling.radius*s.sampling.radius < base := by unfold base; have := Nat.mul_lt_mul_of_lt_of_lt r r; omega
  have e : s.sampling.radius*s.sampling.radius*s.n*s.m = s.energy := by
    unfold Shape.energy; ring
  have lim : s.energy+1 < base*base := by unfold base; have := energy_limit h; omega
  have fit : s.energy < base*base := by omega
  have prod : s.sampling.radius*s.sampling.radius*s.n*s.m < base*base := e.symm ▸ fit
  rw [energy,wide_eq r r,extend_eq h.m_range.2,mul_eq rr n,timesWord_eq m prod,e,
    ← addWord_eq (by decide) fit lim]
  unfold total addWord
  have commute (a b : ℕ) : DoubleWord.add a b = DoubleWord.add b a :=
    congrArg (· % 2^128) (Nat.add_comm a b)
  rw [commute (up _ ) (up 1)]

def small (p : Pair) : Bool :=
  let a := bit (Cmp.lt.on 64 false p.1 1006632961)
  let b := bit (Cmp.eq.on 64 true p.2 0)
  taken ((b &&& a)%2^1)

def large (p : Pair) : Bool :=
  let a := bit (Cmp.eq.on 64 true p.2 0)
  let b := bit (Cmp.ne.on 64 true p.2 0)
  let c := if b = 0 then 0 else 4294967295
  let d := bit (Cmp.gt.on 64 false p.1 1006632960)
  let e := if d = 0 then 0 else 4294967295
  let f := if a = 0 then c else e
  taken (bit (Cmp.eq.on 32 false ((f &&& 1)%2^32) 1))

private theorem small_bool (a b : Bool) :
    taken ((bit a &&& bit b)%2^1) = (a && b) := by cases a <;> cases b <;> rfl

private theorem large_bool (a b : Bool) :
    let c := if bit (!a) = 0 then 0 else 4294967295
    let e := if bit b = 0 then 0 else 4294967295
    let f := if bit a = 0 then c else e
    taken (bit (Cmp.eq.on 32 false ((f &&& 1)%2^32) 1)) = (!a || b) := by
  cases a <;> cases b <;> rfl

theorem less64 {x y : ℕ} (hx : x < base) (hy : y < base) :
    Cmp.lt.on 64 false x y = decide (x < y) := by
  unfold base at hx hy
  simp only [Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy,Int.ofNat_lt]

theorem greater64 {x y : ℕ} (hx : x < base) (hy : y < base) :
    Cmp.gt.on 64 false x y = decide (y < x) := by
  unfold base at hx hy
  simp only [Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Int.ofNat_lt]

private theorem comparisons (p : Pair) (hl : p.1 < base) (hu : p.2 < base) :
    small p = (decide (p.2 = 0) && decide (p.1 < 1006632961)) ∧
    large p = (!decide (p.2 = 0) || decide (p.1 > 1006632960)) := by
  have eq : Cmp.eq.on 64 true p.2 0 = decide (p.2 = 0) :=
    Bool.eq_iff_iff.mpr ((signed64 hu (by decide)).trans decide_eq_true_iff.symm)
  have ne : Cmp.ne.on 64 true p.2 0 = !decide (p.2 = 0) := by
    rw [← eq]
    rfl
  have lt := less64 hl (show 1006632961 < base by decide)
  have gt := greater64 hl (show 1006632960 < base by decide)
  constructor
  · rw [small,lt,eq]
    exact small_bool _ _
  · rw [large,ne,eq,gt]
    exact large_bool _ _

private theorem tests_of_lt (n : ℕ) (hi : n/base < base) :
    small (limbs n) = !decide (n > 1006632960) ∧ large (limbs n) = decide (n > 1006632960) := by
  have ⟨a,b⟩ := comparisons (limbs n) (lo_lt n) hi
  rw [a,b]
  change (decide (n/2^64 = 0) && decide (n%2^64 < 1006632961)) =
      !decide (1006632960 < n) ∧
    (!decide (n/2^64 = 0) || decide (1006632960 < n%2^64)) = decide (1006632960 < n)
  by_cases big : n > 1006632960
  · rw [decide_eq_true (show 1006632960 < n from big)]
    by_cases h : n/2^64 = 0
    · have p : n%2^64 > 1006632960 := by omega
      rw [decide_eq_true h,decide_eq_true (show 1006632960 < n%2^64 from p),
        decide_eq_false (show ¬n%2^64 < 1006632961 by omega)]
      exact ⟨rfl,rfl⟩
    · rw [decide_eq_false h]
      exact ⟨rfl,rfl⟩
  · rw [decide_eq_false (show ¬1006632960 < n from big),decide_eq_true (show n/2^64 = 0 by omega),
      decide_eq_false (show ¬1006632960 < n%2^64 by omega),
      decide_eq_true (show n%2^64 < 1006632961 by omega)]
    exact ⟨rfl,rfl⟩

theorem tests (h : s.Valid) :
    small (energy s (extend s.n)) = !s.wideGram ∧ large (energy s s.n) = s.wideGram := by
  rw [extend_eq (by have := h.n_le; omega),energy_eq h]
  exact tests_of_lt _ (by unfold base; have := energy_limit h; omega)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideOp
