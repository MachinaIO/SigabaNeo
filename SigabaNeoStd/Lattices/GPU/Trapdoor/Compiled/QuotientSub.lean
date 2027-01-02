import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffALU
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffPack

/-!
# The borrow chain that subtracts the denominator from the quotient remainder

The quotient loops of white and gadget subtract a twelve-word denominator `y` from the
remainder `x`, from the least significant word up. Each word has a 64-bit accumulator, and
an arithmetic shift by 63 turns its sign into the borrow of the next word. `acc x y k` is
accumulator `k`, and its low half is word `k` of `x - y` whenever `y ≤ x`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Sub
open PtxSym Lachesis

set_option exponentiation.threshold 512

/-- The zero-extended difference of word `k` before the borrow is added. -/
def diff (x y k : ℕ) : ℕ := (Fixed.word x k + 2^64 - Fixed.word y k) % 2^64

/-- The accumulator of word `k`. -/
def acc (x y : ℕ) : ℕ → ℕ
  | 0 => diff x y 0
  | k+1 => (diff x y (k+1) + Cutoff.ext (acc x y k)) % 2^64

theorem word_lt (x k : ℕ) : Fixed.word x k < 2^32 := Nat.mod_lt _ (by decide)

theorem diff_lt (x y k : ℕ) : diff x y k < 2^64 := Nat.mod_lt _ (by decide)

theorem acc_lt (x y : ℕ) : ∀ k, acc x y k < 2^64
  | 0 => diff_lt x y 0
  | _+1 => Nat.mod_lt _ (by decide)

/-- Comparing two numbers with a common radix: the high digits decide unless they agree. -/
theorem lex {P a b r q : ℕ} (hr : r < P) (hq : q < P) :
    r + P*a < q + P*b ↔ a < b ∨ (a = b ∧ r < q) := by
  rcases Nat.lt_trichotomy a b with h|rfl|h
  · have := Nat.mul_le_mul_left P (show a+1 ≤ b from h)
    rw [Nat.mul_succ] at this
    constructor
    · exact fun _ => .inl h
    · intro _
      omega
  · constructor
    · intro _
      exact .inr ⟨rfl,by omega⟩
    · rintro (h|⟨_,h⟩) <;> omega
  · have := Nat.mul_le_mul_left P (show b+1 ≤ a from h)
    rw [Nat.mul_succ] at this
    constructor
    · intro _
      omega
    · rintro (h'|⟨h',_⟩) <;> omega

theorem low_split (x k : ℕ) :
    x % 2^(32*(k+1)) = x % 2^(32*k) + 2^(32*k) * Fixed.word x k := by
  rw [show 2^(32*(k+1)) = 2^(32*k) * 2^32 by rw [← pow_add]; rfl, Nat.mod_mul]
  rfl

/-- The low `k+1` words borrow exactly when word `k` does, counting the borrow below it. -/
theorem borrow_iff (x y k : ℕ) :
    x % 2^(32*(k+1)) < y % 2^(32*(k+1)) ↔
      Fixed.word x k < Fixed.word y k ∨
        (Fixed.word x k = Fixed.word y k ∧ x % 2^(32*k) < y % 2^(32*k)) := by
  rw [low_split,low_split]
  exact lex (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))

/-- A word of the difference loses the borrow of the words below it. -/
theorem word_sub {x y : ℕ} (h : y ≤ x) (k : ℕ) :
    Fixed.word (x-y) k =
      (Fixed.word x k + 2^32 - Fixed.word y k -
        if x % 2^(32*k) < y % 2^(32*k) then 1 else 0) % 2^32 := by
  have hP : 0 < 2^(32*k) := by positivity
  have dx := Nat.div_add_mod x (2^(32*k))
  have dy := Nat.div_add_mod y (2^(32*k))
  have rx := Nat.mod_lt x hP
  have ry := Nat.mod_lt y hP
  unfold Fixed.word
  generalize 2^(32*k) = P at hP dx dy rx ry ⊢
  generalize x / P = a at dx ⊢
  generalize x % P = r at dx rx ⊢
  generalize y / P = b at dy ⊢
  generalize y % P = q at dy ry ⊢
  subst dx dy
  by_cases c : r < q
  · rw [ite_eq_left c]
    have hb : b+1 ≤ a := by
      by_contra n
      have := Nat.mul_le_mul_left P (show a ≤ b by omega)
      omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
    have e : P*(b+1+d) + r - (P*b+q) = (P+r-q) + P*d := by
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
      omega
    rw [e,Nat.add_mul_div_left _ _ hP,Nat.div_eq_of_lt (by omega)]
    omega
  · rw [ite_eq_right c]
    have hb : b ≤ a := by
      by_contra n
      have := Nat.mul_le_mul_left P (show a+1 ≤ b by omega)
      rw [Nat.mul_succ] at this
      omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
    have e : P*(b+d) + r - (P*b+q) = (r-q) + P*d := by
      rw [Nat.mul_add]
      omega
    rw [e,Nat.add_mul_div_left _ _ hP,Nat.div_eq_of_lt (by omega)]
    omega

theorem ext_step {a b : ℕ} {p q : Prop} [Decidable p] [Decidable q]
    (ha : a < 2^32) (hb : b < 2^32) (h : q ↔ a < b ∨ (a = b ∧ p)) :
    Cutoff.ext (((a + 2^64 - b) % 2^64 + if p then 2^64-1 else 0) % 2^64) =
      if q then 2^64-1 else 0 := by
  unfold Cutoff.ext
  by_cases hp : p <;> by_cases hq : q <;>
    simp only [hp,hq,↓reduceIte,and_true,and_false,or_false,true_iff,false_iff] at h ⊢ <;>
    split <;> omega

/-- The sign of accumulator `k` is the borrow into word `k+1`. -/
theorem ext_acc (x y : ℕ) : ∀ k,
    Cutoff.ext (acc x y k) = if x % 2^(32*(k+1)) < y % 2^(32*(k+1)) then 2^64-1 else 0
  | 0 => by
    have h := ext_step (p := False) (word_lt x 0) (word_lt y 0)
      ((borrow_iff x y 0).trans (by simp [Nat.mod_one]))
    rw [← h,acc,diff]
    simp
  | k+1 => by
    rw [acc,ext_acc x y k,diff]
    exact ext_step (word_lt x (k+1)) (word_lt y (k+1)) (borrow_iff x y (k+1))

/-- The low half of an accumulator is the matching word of the difference. -/
theorem acc_low {x y : ℕ} (h : y ≤ x) : ∀ k, acc x y k % 2^32 = Fixed.word (x-y) k
  | 0 => by
    have hx := word_lt x 0
    have hy := word_lt y 0
    rw [word_sub h,acc,diff]
    simp only [Nat.mul_zero,pow_zero,Nat.mod_one,Nat.lt_irrefl,ite_false]
    omega
  | k+1 => by
    have hx := word_lt x (k+1)
    have hy := word_lt y (k+1)
    rw [word_sub h,acc,ext_acc,diff]
    split <;> omega

theorem add_apply (a b : ℕ) : (AluOp.add 64).apply [a,b] = (a+b) % 2^64 := rfl

def difference (x y k : ℕ) :=
  (AluOp.sub 64).apply [(AluOp.cvt 64 32 false).apply [Fixed.word x k],Fixed.word y k]

def chain (x y : ℕ) : ℕ → ℕ
  | 0 => difference x y 0
  | j+1 => (AluOp.add 64).apply
      [difference x y (j+1),(AluOp.shr 64 true).apply [chain x y j,63]]

theorem difference_eq (x y k : ℕ) : difference x y k = diff x y k := by
  rw [difference,Cutoff.cvt_u64_u32 (word_lt _ _)]
  exact Cutoff.sub_nat (by have := word_lt x k; omega) (by have := word_lt y k; omega)

theorem chain_eq (x y k : ℕ) : chain x y k = acc x y k := by
  induction k with
  | zero => exact difference_eq x y 0
  | succ k ih =>
    rw [chain,difference_eq,ih,Cutoff.shr_s64_63 _ (acc_lt ..),add_apply,acc]

theorem borrow {x y : ℕ} (h : y ≤ x) (i : ℕ) :
    (AluOp.cvt 32 64 false).apply [chain x y i] = Fixed.word (x-y) i := by
  rw [chain_eq,Cutoff.cvt_apply,acc_low h]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Sub
