import SigabaNeoStd.Lattices.GPU.Runtime.DecomposeValue

namespace SigabaNeo.Lattices.GPU.Runtime.Decompose
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5100000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {d k j z : ℕ}

open IntOp
namespace Input
def midpoint (q : ℕ) :=
  IntOp.choose (2^63) (shr (q%B) 1) (AluOp.apply (.setp .eq 64 true) [q%B,0])

def negPred (v : Input) (i : ℕ) :=
  both (AluOp.apply (.setp .ne 64 true) [v.balanced.toNat,0])
    (AluOp.apply (.setp .gt 64 false) [v.raw i,midpoint (v.q i)])

def diff (v : Input) (i : ℕ) :=
  IntOp.choose (DoubleWord.minus (v.q i%B) (v.raw i)) (v.raw i) (v.negPred i)

def shiftRound (a n : ℕ) :=
  let hi := IntOp.choose (shr a (AluOp.apply (.cvt 32 64 false) [n])) 0 (ltU 64 n 64)
  let lo := IntOp.choose (mask (shr a (AluOp.apply (.cvt 32 64 false) [plus n 18446744073709551615])) 1) 0 (ltU 64 n 65)
  plus lo hi
end Input

theorem toNat (f : Bool) : IntOp.choose 1 0 (bit f) = f.toNat := by cases f <;> rfl

theorem midpoint_eq (pos : 0 < x) (lim : x ≤ B) : Input.midpoint x = x/2 := by
  have b : x%B < B := Nat.mod_lt _ (by decide)
  rw [Input.midpoint,eq64 b (by decide),choose_eq,shr_eq b (by decide),pow_one]
  simp only [decide_eq_true_eq]
  split <;> omega

theorem negPred_eq (h : Valid v) (i : ℕ) : v.negPred i = bit (v.negative i) := by
  obtain ⟨a,b⟩ := h.q i
  rw [Input.negPred,midpoint_eq a b,nzFlag,gtU_eq ((h.raw i).trans_le b) (by omega),both_eq]
  rfl

theorem diff_eq (h : Valid v) (i : ℕ) : v.diff i = v.magnitude i := by
  have := h.raw i
  have := (h.q i).2
  rw [Input.diff,negPred_eq h,choose_eq,Input.magnitude]
  split
  · rename_i e
    simp only [Input.negative,Bool.and_eq_true,decide_eq_true_eq] at e
    rw [minus_eq _ _ (by unfold base;omega)]
    unfold base;omega
  · rfl

theorem adj_eq (h : Valid v) (i : ℕ) :
    minus (v.magnitude i) (IntOp.choose 1 0 (bit (v.negative i))) = v.adjusted i := by
  have := h.adj i
  have := (h.magLimit i).1
  rw [Input.adjusted,toNat,minus_eq _ _ (by omega)]
  unfold base;omega

theorem shift_lt (v : Input) : v.shiftWord < B := by unfold Input.shiftWord;omega

theorem shift_eq (hx : x < B) (hs : 0 < d) :
    Input.shiftRound x (min d 65) = Input.rounded x d := by
  have b : min d 65 < B := by omega
  have n {j : ℕ} (b : j < 2^32) : AluOp.apply (.cvt 32 64 false) [j] = j := IntOp.narrow_eq b
  have m : plus (min d 65) 18446744073709551615 = min d 65-1 := by rw [plus_eq];unfold base;omega
  have hi : IntOp.choose (shr x (AluOp.apply (.cvt 32 64 false) [min d 65])) 0 (ltU 64 (min d 65) 64) = x/2^d := by
    rw [ltU_eq b (by decide),choose_eq]
    simp only [decide_eq_true_eq]
    split
    · rw [n (by omega),shr_eq hx (by omega),Nat.min_eq_left (by omega)]
    · exact (Nat.div_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide)
        (show 64 ≤ d by omega)))).symm
  have lo : IntOp.choose (mask (shr x (AluOp.apply (.cvt 32 64 false) [plus (min d 65) 18446744073709551615])) 1) 0
      (ltU 64 (min d 65) 65) = x/2^(d-1)%2 := by
    rw [ltU_eq b (by decide),choose_eq]
    simp only [decide_eq_true_eq]
    split
    · rw [m,n (by omega),shr_eq hx (by omega),Nat.min_eq_left (by omega)]
      exact mask_eq _ (by decide : 1 ≤ 64)
    · rw [Nat.div_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide)
        (show 64 ≤ d-1 by omega))),Nat.zero_mod]
  rw [Input.shiftRound,hi,lo,plus_eq,Nat.add_comm]
  exact Nat.mod_eq_of_lt ((rounded_le x hs).trans_lt hx)

theorem seed_eq (h : Valid v) (i : ℕ) (hs : v.shift ≠ 0) :
    Input.shiftRound (minus (v.magnitude i) (IntOp.choose 1 0 (bit (v.negative i))))
      v.shiftWord = v.seed i := by
  rw [adj_eq h,Input.seed,ite_eq_right hs]
  exact shift_eq ((Nat.sub_le ..).trans_lt (h.magLimit i).1) (Nat.pos_of_ne_zero hs)

end SigabaNeo.Lattices.GPU.Runtime.Decompose
