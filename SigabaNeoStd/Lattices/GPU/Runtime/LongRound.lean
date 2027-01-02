import SigabaNeoStd.Lattices.GPU.Runtime.LongWord

namespace SigabaNeo.Lattices.GPU.Runtime.LongWord
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {x y a b c m n p k j : ℕ}

/-! Add a rounding bit and compare all words with the modulus and zero.
The comparison covers the entire magnitude even when the low words agree. -/

def propagated (x c j : ℕ) := transfer 0 0 x c j

theorem roundStep (x c j : ℕ) :
    propagated x c (j+1) = (part x j+propagated x c j)/B := by
  rw [propagated,transfer,zero_mul,zero_add];rfl

theorem increment (x c j : ℕ) :
    plus (part x j) (propagated x c j) = part (x+c) j := by
  have e := column 0 0 x c j
  rw [zero_mul,zero_add,zero_mul,zero_add] at e
  rw [plus_eq];exact e

theorem oneBit (hc : c ≤ 1) (x j : ℕ) : propagated x c j ≤ 1 := by
  induction j with
  | zero => exact hc
  | succ j ih => rw [roundStep];have := fits x j;omega

def nextCarry (y c : ℕ) :=
  IntOp.choose 1 0 (both (AluOp.apply (.setp .eq 64 true) [y,0])
    (AluOp.apply (.setp .ne 64 true) [c,0]))

theorem wrapped (hx : x < B) (hc : c ≤ 1) : nextCarry (plus x c) c = (x+c)/B := by
  rw [nextCarry,plus_eq,eq64 (Nat.mod_lt _ (by decide)) (by decide),
    ne64 (by omega) (by decide),both_eq,choose_eq]
  split <;> simp only [Bool.and_eq_true,decide_eq_true_eq] at * <;> omega

theorem propagate (hc : c ≤ 1) (x j : ℕ) :
    nextCarry (plus (part x j) (propagated x c j)) (propagated x c j) =
      propagated x c (j+1) := by
  rw [wrapped (fits ..) (oneBit hc ..),roundStep]

def same (x y : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => same x y j && decide (part x j = part y j)

theorem same_iff (x y j : ℕ) :
    same x y j = true ↔ ∀ k < j, part x k = part y k := by
  induction j with
  | zero => simp [same]
  | succ j ih =>
    rw [same,Bool.and_eq_true,ih,decide_eq_true_eq]
    constructor
    · rintro ⟨all,last⟩ k hk
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | lt
      · exact last
      · exact all _ lt
    · intro all
      exact ⟨fun k hk => all k (by omega),all _ (by omega)⟩

theorem same_all (hx : x < B^n) (hy : y < B^n) : same x y n = decide (x = y) := by
  rw [Bool.eq_iff_iff,decide_eq_true_eq,same_iff]
  constructor
  · intro h
    exact (Digits.join hx).symm.trans ((Digits.pack_congr h).trans (Digits.join hy))
  · rintro rfl _ _;rfl

def matchWord (a x y : ℕ) := AluOp.apply (.and 32)
  [a,IntOp.choose 1 0 (AluOp.apply (.setp .eq 64 true) [x,y])]
def nzPred (a x : ℕ) :=
  let b := IntOp.choose 1 0 (AluOp.apply (.setp .ne 64 true) [x,0])
  AluOp.apply (.setp .ne 32 true) [AluOp.apply (.or 32) [a,b],0]

theorem matching (x y j : ℕ) :
    matchWord (same x y j).toNat (part x j) (part y j) = (same x y (j+1)).toNat := by
  rw [matchWord,eq64 (fits ..) (fits ..),same]
  cases same x y j <;> cases decide (part x j = part y j) <;> rfl

theorem nonzeroWord (x j : ℕ) :
    IntOp.choose 1 0 (nzPred (!same x 0 j).toNat (part x j)) = (!same x 0 (j+1)).toNat := by
  rw [nzPred,ne64 (fits ..) (by decide),same,show part 0 j = 0 by simp [part,Digits.digit],
    show decide (part x j ≠ 0) = !decide (part x j = 0) from decide_not]
  cases same x 0 j <;> cases decide (part x j = 0) <;> rfl

end SigabaNeo.Lattices.GPU.Runtime.LongWord
