import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionWindow

/-! # Product of a 256-bit word array and an arbitrary 64-bit factor -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 32768
set_option maxHeartbeats 6300000


namespace Product

set_option exponentiation.threshold 1024

def up (x : ℕ) := AluOp.apply (.shr 64 false) [x,32]
def mul (a y : ℕ) := a*y%2^64
def digit (a y c : ℕ) := (mul a y+Window.low c)%2^64
def next (b y c r : ℕ) := ((up r+up c)%2^64+mul b y)%2^64

def carry (a b : ℕ) (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => (up (mul a (w 0))+mul b (w 0))%2^64
  | k+1 => next b (w (k+1)) (carry a b w k) (digit a (w (k+1)) (carry a b w k))

def out (a b : ℕ) (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => mul a (w 0)
  | k+1 => digit a (w (k+1)) (carry a b w k)

def facRow (F x k : ℕ) : ℕ := F * (x % 2^(32*(k+1))) / 2^(32*k)

variable {a b c y F x : ℕ} {w : ℕ → ℕ}
theorem facRow_succ (F x k : ℕ) :
    facRow F x (k+1) = facRow F x k / 2^32 + F * Fixed.word x (k+1) := by
  unfold facRow Fixed.word
  have b : (2:ℕ)^(32*(k+1)) = 2^(32*k) * 2^32 := by rw [← pow_add]; rfl
  rw [show 32*(k+1+1) = 32*(k+1)+32 by ring,pow_add,Nat.mod_mul,
    show F * (x % 2^(32*(k+1)) + 2^(32*(k+1)) * (x / 2^(32*(k+1)) % 2^32)) =
      F * (x % 2^(32*(k+1))) + 2^(32*(k+1)) * (F * (x / 2^(32*(k+1)) % 2^32)) by ring,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_div_eq_div_mul,← b]

theorem facRow_word (F x k : ℕ) : facRow F x k % 2^32 = Fixed.word (x * F) k := by
  unfold facRow Fixed.word
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,← pow_add,
    show 32*k+32 = 32*(k+1) by ring,Nat.mul_mod_mod,Nat.mul_comm]

theorem facRow_last (F : ℕ) (hx : x < 2^256) : facRow F x 7 / 2^32 = x * F / 2^256 := by
  unfold facRow
  rw [Nat.div_div_eq_div_mul,Nat.mod_eq_of_lt hx,Nat.mul_comm]
  norm_num


theorem up_eq (hx : x < 2^64) : up x = x/2^32 := by
  change (x%2^64) >>> 32 = _
  rw [Nat.mod_eq_of_lt hx,Nat.shiftRight_eq_div_pow]

theorem mul_lt (ha : a < 2^32) (hy : y < 2^32) : a*y < 2^64 := by
  have h := Nat.mul_lt_mul_of_lt_of_lt ha hy
  exact h

theorem step (hF : F = a+2^32*b) (ha : a < 2^32) (hb : b < 2^32)
    (hy : y < 2^32) (hc : c < 2^64) :
    next b y c (digit a y c) = (c+F*y)/2^32 ∧
    digit a y c%2^32 = (c+F*y)%2^32 ∧ (c+F*y)/2^32 < 2^64 := by
  have low := Nat.mul_le_mul (show a ≤ 2^32-1 by omega) (show y ≤ 2^32-1 by omega)
  have high := Nat.mul_le_mul (show b ≤ 2^32-1 by omega) (show y ≤ 2^32-1 by omega)
  have e : F*y = a*y + 2^32*(b*y) := by rw [hF,Nat.add_mul,Nat.mul_assoc]
  have d : digit a y c = a*y+c%2^32 := by
    rw [digit,Window.low_eq,mul,Nat.mod_eq_of_lt (mul_lt ha hy),Nat.mod_eq_of_lt (by omega)]
  rw [next,up_eq (by omega),up_eq hc,mul,Nat.mod_eq_of_lt (mul_lt hb hy),e,d]
  omega

structure Parts (a b : ℕ) (w : ℕ → ℕ) (F x : ℕ) : Prop where
  a32 : a < 2^32
  b32 : b < 2^32
  combine : F = a+2^32*b
  limbs : ∀ i < 8, w i = Fixed.word x i
  size : x < 2^256

theorem Parts.row (h : Parts a b w F x) (k : ℕ) (hk : k < 8) :
    carry a b w k = facRow F x k/2^32 ∧
    out a b w k%2^32 = facRow F x k%2^32 ∧ facRow F x k/2^32 < 2^64 := by
  have hw (i : ℕ) (hi : i < 8) : w i < 2^32 := h.limbs i hi ▸ Fixed.word_lt _ _
  induction k with
  | zero =>
    have e : facRow F x 0 = F*w 0 := by simp [h.limbs 0 hk,facRow,Fixed.word]
    rw [carry,out,e]
    have r := step h.combine h.a32 h.b32 (hw 0 hk) (c:=0) (by decide)
    have d : digit a (w 0) 0 = mul a (w 0) := by simp [digit,mul,Window.low_eq]
    have u : up 0 = 0 := rfl
    have m : up (mul a (w 0)) < 2^64 := by
      rw [up_eq (show mul a (w 0) < 2^64 from Nat.mod_lt _ (by decide))]
      unfold mul;omega
    simpa only [next,d,u,Nat.add_zero,Nat.zero_add,Nat.mod_eq_of_lt m] using r
  | succ k ih =>
    have prev := ih (by omega)
    rw [carry,out,facRow_succ,← prev.1,← h.limbs _ hk]
    exact step h.combine h.a32 h.b32 (hw _ hk) (prev.1.symm ▸ prev.2.2)

theorem Parts.result (h : Parts a b w F x) (k : ℕ) (hk : k < 8) :
    out a b w k%2^32 = Fixed.word (x*F) k :=
  (h.row k hk).2.1.trans (facRow_word _ _ _)

theorem Parts.last (h : Parts a b w F x) :
    carry a b w 7 = x*F/2^256 := (h.row 7 (by decide)).1.trans (facRow_last _ h.size)

theorem Parts.top (h : Parts a b w F x) :
    up (carry a b w 7)%2^32 = Fixed.word (x*F) 9 := by
  have r := h.row 7 (by decide)
  rw [up_eq (r.1.symm ▸ r.2.2),h.last,Nat.div_div_eq_div_mul];rfl

theorem Parts.trailing (h : Parts a b w F x) (k : ℕ) (hk : 10 ≤ k) :
    Fixed.word (x*F) k = 0 := by
  have hf : F < 2^64 := by have := h.a32;have := h.b32;have := h.combine;omega
  have bound := Nat.mul_lt_mul_of_lt_of_lt h.size hf
  exact Window.zero (n:=10) bound hk

end Product

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
