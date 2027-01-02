import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionWindow
import SigabaNeoStd.GPU.PTX.Block.Conditions

/-! # Propagating a borrow and clamping the lower endpoint -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 32768
set_option maxHeartbeats 5600000


namespace Endpoints

set_option exponentiation.threshold 512

def sign (v : ℕ) := AluOp.apply (.shr 64 true) [v,63]

def sub (x : ℕ) : ℕ → ℕ
  | 0 => (Fixed.word x 0+(2^64-256))%2^64
  | k+1 => (Fixed.word x (k+1)+sign (sub x k))%2^64

def borrow (x : ℕ) := IntOp.narrow (Window.shr (sub x 6) 63)

def last (x : ℕ) := AluOp.apply (.sub 32) [Fixed.word x 7,borrow x]

theorem sub_lt (x i : ℕ) : sub x i < 2^64 := by
  cases i <;> exact Nat.mod_lt _ (by decide)

theorem sign_eq {v : ℕ} (hv : v < 2^64) :
    sign v = if v < 2^63 then 0 else 2^64-1 := by
  change ofInt 64 (Lachesis.toInt 64 v / 2^63) = _
  unfold ofInt Lachesis.toInt
  split <;> split <;> omega

theorem pow_gt (k : ℕ) : 2^32 ≤ 2^(32*(k+1)) :=
  Nat.pow_le_pow_right (by decide) (by omega)

/-- The low `k+2` words are below 256 exactly when the low `k+1` words are and the next
word is zero. -/
theorem low_iff (x k : ℕ) :
    x % 2^(32*(k+1+1)) < 256 ↔ x % 2^(32*(k+1)) < 256 ∧ Fixed.word x (k+1) = 0 := by
  have hP := pow_gt k
  have e : 2^(32*(k+1+1)) = 2^(32*(k+1)) * 2^32 := by rw [← pow_add]; rfl
  unfold Fixed.word
  rw [e,Nat.mod_mul]
  generalize 2^(32*(k+1)) = P at hP ⊢
  generalize x / P % 2^32 = w
  generalize x % P = r
  rcases Nat.eq_zero_or_pos w with rfl|hw
  · simp
  · have := Nat.le_mul_of_pos_right P hw
    constructor
    · intro h
      omega
    · rintro ⟨_,h⟩
      omega


theorem sign_sub (x : ℕ) : ∀ k,
    sign (sub x k) = if x % 2^(32*(k+1)) < 256 then 2^64-1 else 0
  | 0 => by
    have hw := Fixed.word_lt x 0
    have e : x % 2^(32*(0+1)) = Fixed.word x 0 := by simp [Fixed.word]
    rw [e,sign_eq (sub_lt _ _),sub]
    by_cases h : Fixed.word x 0 < 256
    · rw [ite_eq_left h,ite_eq_right (by omega)]
    · rw [ite_eq_right h,ite_eq_left (by omega)]
  | k+1 => by
    have hw := Fixed.word_lt x (k+1)
    have hl := low_iff x k
    rw [sign_eq (sub_lt _ _),sub,sign_sub x k]
    by_cases h : x % 2^(32*(k+1)) < 256
    · rw [ite_eq_left h]
      by_cases z : Fixed.word x (k+1) = 0
      · rw [ite_eq_left (hl.mpr ⟨h,z⟩),ite_eq_right (by omega)]
      · rw [ite_eq_right (fun a => z (hl.mp a).2),ite_eq_left (by omega)]
    · rw [ite_eq_right h,ite_eq_right (fun a => h (hl.mp a).1),ite_eq_left (by omega)]


theorem sub_low {x : ℕ} (hx : 256 ≤ x) (k : ℕ) :
    Fixed.word (x-256) (k+1) =
      (Fixed.word x (k+1) + 2^32 - if x % 2^(32*(k+1)) < 256 then 1 else 0) % 2^32 := by
  have hP := pow_gt k
  have hd := Nat.div_add_mod x (2^(32*(k+1)))
  have hr := Nat.mod_lt x (show 0 < 2^(32*(k+1)) by positivity)
  unfold Fixed.word
  generalize 2^(32*(k+1)) = P at hP hd hr ⊢
  generalize x / P = q at hd ⊢
  generalize x % P = r at hd hr ⊢
  by_cases h : r < 256
  · rw [ite_eq_left h]
    obtain _|q := q
    · omega
    · rw [Nat.mul_succ] at hd
      have e : x - 256 = (P + r - 256) + P*q := by omega
      rw [e,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega)]
      omega
  · rw [ite_eq_right h]
    have e : x - 256 = (r - 256) + P*q := by omega
    rw [e,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega)]
    omega


variable {x i : ℕ}

theorem low (hx : 256 ≤ x) (i : ℕ) : sub x i%2^32 = Fixed.word (x-256) i := by
  cases i with
  | zero => simp only [sub,Fixed.word,Nat.mul_zero,pow_zero,Nat.div_one];omega
  | succ k =>
    have hw := Fixed.word_lt x (k+1)
    rw [sub,sign_sub,sub_low hx]
    split <;> omega

theorem narrowed (hx : 256 ≤ x) (i : ℕ) :
    IntOp.narrow (sub x i) = Fixed.word (x-256) i := by
  rw [IntOp.narrow,Nat.mod_eq_of_lt (sub_lt x i),low hx]

theorem sixthLower (hx : 256 ≤ x) :
    Window.low (sub x 6) = Fixed.word (x-256) 6 := by rw [Window.low_eq,low hx]

private theorem takeBorrow {v : ℕ} {P : Prop} [Decidable P] (h : v < 2^64)
    (a : sign v = if P then 2^64-1 else 0) :
    IntOp.narrow (Window.shr v 63) = if P then 1 else 0 := by
  rw [sign_eq h] at a
  change IntOp.narrow ((v%2^64) >>> 63) = _
  rw [Nat.mod_eq_of_lt h,Nat.shiftRight_eq_div_pow,IntOp.narrow]
  split_ifs at a ⊢ <;> omega

private theorem minusBorrow {v z : ℕ} {P : Prop} [Decidable P]
    (b : z = if P then 1 else 0) :
    AluOp.apply (.sub 32) [v,z] = (v+2^32-(if P then 1 else 0))%2^32 := by
  have le : z ≤ v+2^32 := by split at b <;> omega
  exact (wrap_sub (w:=32) v z le).trans (congrArg (fun k => (v+2^32-k)%2^32) b)

theorem last_eq (hx : 256 ≤ x) : last x = Fixed.word (x-256) 7 :=
  (minusBorrow (v:=Fixed.word x 7) (takeBorrow (sub_lt x 6) (sign_sub x 6))).trans
    (sub_low hx 6).symm

theorem rawLast (hx : 256 ≤ x) {w : ℕ} (hw : IntOp.narrow w = Fixed.word x 7) :
    IntOp.narrow ((w+sign (sub x 6))%2^64) = Fixed.word (x-256) 7 := by
  have e := narrowed hx 7
  rw [sub] at e
  have eq (a b : ℕ) : IntOp.narrow ((a+b)%2^64) = (IntOp.narrow a+b)%2^32 := by
    simp only [IntOp.narrow,Nat.mod_mod,Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64),Nat.mod_add_mod]
  rw [eq,hw]
  rw [eq,narrow_eq (Fixed.word_lt _ _)] at e
  exact e

theorem rawShift (hx : 256 ≤ x) {w : ℕ} (hw : IntOp.narrow w = Fixed.word x 7) :
    (((w+sign (sub x 6))%2^64) <<< 32)%2^64 = (Fixed.word (x-256) 7 <<< 32)%2^64 := by
  have h := rawLast hx hw
  unfold IntOp.narrow at h
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  omega

end Endpoints

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
