import SigabaNeoStd.GPU.PTX.Block.Cuts
import SigabaNeoStd.Lattices.GPU.Reciprocal

/-! # Binary exponentiation shared by the two key generation grids -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Power

open Lachesis PtxSym PtxSym.Block PtxSym.Block.Scalar
open PtxSym.Block.Scalar.DoubleWord

def evenTest (x : ℕ) :=
  let a := AluOp.apply (.and 64) [x,1]
  let b := AluOp.apply (.setp .eq 64 false) [a,1]
  let c := AluOp.apply (.xor 1) [b,0]
  IntOp.taken (AluOp.apply (.not 1) [c])

def half (k : ℕ) := AluOp.apply (.shr 64 false) [k,1]

def stop (x : ℕ) := IntOp.taken (AluOp.apply (.setp .eq 64 true) [x,0])

def more (x : ℕ) := IntOp.taken (AluOp.apply (.setp .ne 64 true) [x,0])

theorem evenTest_eq (x : ℕ) : evenTest x = decide (x%2 = 0) := by
  have h : AluOp.apply (.and 64) [x,1] = x%2 := by
    change (x &&& (2^1-1))%2^64 = _
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]
  dsimp only [evenTest]
  rw [h]
  have : x%2 = 0 ∨ x%2 = 1 := by omega
  rcases this with e|e <;> rw [e] <;> rfl

theorem half_eq {x : ℕ} (hx : x < base) : half x = x/2 := by
  change (x%base) >>> 1 = _
  rw [Nat.mod_eq_of_lt hx,Nat.shiftRight_eq_div_pow]

theorem stop_eq {x : ℕ} (hx : x < base) : stop x = decide (x = 0) := by
  change IntOp.taken (IntOp.bit (Cmp.eq.on 64 true x 0)) = _
  rw [IntOp.taken_bit,Bool.eq_iff_iff,IntOp.signed64 hx (by decide),decide_eq_true_eq]

theorem more_eq {x : ℕ} (hx : x < base) : more x = decide (x ≠ 0) := by
  have h : Cmp.ne.on 64 true x 0 = !(Cmp.eq.on 64 true x 0) := rfl
  change IntOp.taken (IntOp.bit (Cmp.ne.on 64 true x 0)) = _
  rw [IntOp.taken_bit,h,← IntOp.taken_bit (Cmp.eq.on 64 true x 0)]
  change (!stop x) = _
  rw [stop_eq hx,decide_not]

def value (p k a r : ℕ) := r*a^k%p

def next (p k a r : ℕ) := if k%2 = 0 then r else r*a%p

theorem value_step (p k a r : ℕ) :
    value p (k/2) (a*a%p) (next p k a r) = value p k a r := by
  unfold value next
  rw [Nat.mul_mod,← Nat.pow_mod,← Nat.mul_mod]
  have e : k%2 = 0 ∨ k%2 = 1 := by omega
  rcases e with h|h
  · rw [ite_eq_left h,← sq,← pow_mul,show 2*(k/2) = k by omega]
  · rw [ite_eq_right (by omega),Nat.mod_mul_mod,← sq,← pow_mul,Nat.mul_assoc,← pow_succ',
      show 2*(k/2)+1 = k by omega]

variable {T : Type} {P : Machine T} {t : T} {R W : Lachesis.Front.Loc → Prop} {M : Mem}
  {p k a r : ℕ}

/-- The loop restores its invariant with a halved exponent. A final
squaring is still checked when the updated exponent is zero. -/
theorem loop (hp : 1 < p) (lim : p < base)
    (entry middle : ℕ → ℕ → ℕ → Thread) (out : ℕ → Thread)
    (mulStep : ∀ d b v, b < p → v < p →
      Through P t R W M (entry d b v) M (middle d b (next p d b v)))
    (squareStep : ∀ d b v, d < base → b < p →
      Through P t R W M (middle d b v) M
        (if d/2 = 0 then out v else entry (d/2) (b*b%p) v))
    (pos : 0 < k) (hk : k < base) (ha : a < p) (hr : r < p) :
    Through P t R W M (entry k a r) M (out (value p k a r)) := by
  induction k using Nat.strong_induction_on generalizing a r with
  | ind k ih =>
    have bridge := (mulStep k a r ha hr).chain (squareStep k a _ hk ha)
    have hv : next p k a r < p := by unfold next; split; exact hr; exact Nat.mod_lt _ (by omega)
    rw [← value_step]
    by_cases last : k/2 = 0
    · rw [ite_eq_left last] at bridge
      rw [last,value,pow_zero,Nat.mul_one,Nat.mod_eq_of_lt hv]
      exact bridge
    rw [ite_eq_right last] at bridge
    exact bridge.chain (ih (k/2) (by omega) (by omega) (by omega) (Nat.mod_lt _ (by omega)) hv)

theorem start (p k a : ℕ) : value p k a 1 = a^k%p := by rw [value,Nat.one_mul]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Power
