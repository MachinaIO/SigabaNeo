import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Mac

/-!
# Register values in an unrolled wide product

Both products use a 32-bit radix. The compiler keeps one carry per
column, adds it to the old word of the row, and reuses symmetric products
in the square. These names track what the registers hold across that
schedule, independently of register allocation.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Mac

set_option exponentiation.threshold 512

/-- A missing constant denotes squaring. -/
structure Shape where
  n : ℕ
  constant : Option ℕ

structure Data (p : Shape) where
  y : ℕ
  bound : y < 2^(32*p.n)
  source : ℕ → ℕ
  low : ∀ i < p.n, source i % 2^32 = Fixed.word y i

variable {p : Shape} (d : Data p)

def Data.x := p.constant.getD d.y

/-- Carry entering the current column. -/
def carry (x y i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => acc x y i j / 2^32

def subtotal (x y i j : ℕ) := carry x y i j + Fixed.word (z x y i) j

theorem column (x y i j : ℕ) :
    subtotal x y i j + Fixed.word x i * Fixed.word y j = acc x y i j := by
  cases j <;> rw [subtotal,carry,acc] <;> omega

theorem subtotal_lt (x y i j : ℕ) : subtotal x y i j < 2^64 :=
  (Nat.le_add_right _ _).trans_lt ((column x y i j).symm ▸ acc_lt x y i j :
    subtotal x y i j + Fixed.word x i * Fixed.word y j < 2^64)

/-- Names for values in the product, including the high bits of a
source register left over from the previous squaring. -/
inductive Tag where
  | pair (left : Bool) (j : ℕ)
  | lhs (i : ℕ)
  | raw (j : ℕ)
  | digit (j : ℕ)
  | mul (i j : ℕ)
  | old (i j : ℕ)
  | carryIn (i j : ℕ)
  | partialSum (i j : ℕ)
  | cell (i j : ℕ)
  | out (i j : ℕ)
  deriving DecidableEq

def chunk (x i : ℕ) := x / 2^(64*i) % 2^64

theorem chunk_lt (x i : ℕ) : chunk x i < 2^64 := Nat.mod_lt _ (by decide)

theorem chunk_low (x i : ℕ) : chunk x i % 2^32 = Fixed.word x (2*i) := by
  rw [chunk,Fixed.word,show 32*(2*i) = 64*i by omega]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide))

theorem chunk_high (x i : ℕ) : chunk x i / 2^32 = Fixed.word x (2*i+1) := by
  rw [chunk,Fixed.word,show 32*(2*i+1) = 64*i+32 by omega,pow_add,
    ← Nat.div_div_eq_div_mul]
  change x / 2^(64*i) % (2^32 * 2^32) / 2^32 = _
  rw [Nat.mod_mul_right_div_self]

def value : Tag → ℕ
  | .pair left j => chunk (if left then d.x else d.y) j
  | .lhs i => Fixed.word d.x i
  | .raw j => d.source j
  | .digit j => Fixed.word d.y j
  | .mul i j => Fixed.word d.x i * Fixed.word d.y j
  | .old i j => Fixed.word (z d.x d.y i) j
  | .carryIn i j => carry d.x d.y i j
  | .partialSum i j => subtotal d.x d.y i j
  | .cell i j => acc d.x d.y i j
  | .out i j => acc d.x d.y i j % 2^32

def term (i j : ℕ) : Tag :=
  if i = 0 ∧ j = 0 then .cell 0 0 else .mul i j

theorem term_eq (i j : ℕ) : value d (term i j) = Fixed.word d.x i * Fixed.word d.y j := by
  unfold term
  split
  next h =>
    rcases h with ⟨rfl,rfl⟩
    simp [value, acc, z_zero, Fixed.word]
  · rfl

theorem term_lt (x y i j : ℕ) : Fixed.word x i * Fixed.word y j < 2^64 :=
  Nat.mul_lt_mul_of_lt_of_lt (c := 2^32) (d := 2^32) (Fixed.word_lt _ _) (Fixed.word_lt _ _)

/-- An already computed product can also serve the reflected position
in a square. The test requires equal factors for this case. -/
def finish (p : Shape) (i j a b : ℕ) : Option Tag :=
  if (i = a ∧ j = b) ∨ (p.constant = none ∧ i = b ∧ j = a)
  then some (.cell i j) else none

theorem finish_eq {i j a b : ℕ} {v : Tag} (h : finish p i j a b = some v) :
    (subtotal d.x d.y i j + value d (.mul a b)) % 2^64 = value d v := by
  unfold finish at h
  split at h
  next ok =>
    cases h
    have e : value d (.mul a b) = Fixed.word d.x i * Fixed.word d.y j := by
      rcases ok with ⟨rfl,rfl⟩ | ⟨h,rfl,rfl⟩
      · rfl
      · simp [Data.x, h, value, Nat.mul_comm]
    rw [e,column,Nat.mod_eq_of_lt (acc_lt _ _ _ _)]
    rfl
  · contradiction

/-- The four addition patterns of the unrolled rows. -/
def plus (p : Shape) : Tag → Tag → Option Tag
  | .carryIn i j, .old a b =>
      if i = a ∧ j = b then some (.partialSum i j) else none
  | .carryIn 0 j, .mul a b => finish p 0 j a b
  | .mul a b, .old i 0 => finish p i 0 a b
  | .partialSum i j, .mul a b => finish p i j a b
  | _, _ => none

theorem plus_eq {a b v : Tag} (h : plus p a b = some v) :
    (value d a + value d b) % 2^64 = value d v := by
  unfold plus at h
  split at h
  · split at h
    next eq =>
      obtain ⟨rfl,rfl⟩ := eq
      cases h
      exact Nat.mod_eq_of_lt (subtotal_lt _ _ _ _)
    · contradiction
  · have e := finish_eq d h
    simpa [subtotal,z_zero,Fixed.word,value] using e
  · rw [Nat.add_comm]
    have e := finish_eq d h
    simpa [subtotal,carry,value] using e
  · exact finish_eq d h
  · contradiction

/-- The highest carry of a row supplies the last old word of the next row. -/
def upper (p : Shape) : Tag → Option Tag
  | .pair left i => some (if left then .lhs (2*i+1) else .digit (2*i+1))
  | .cell i j =>
    if j+1 = p.n then some (.old (i+1) j) else some (.carryIn i (j+1))
  | _ => none

theorem upper_eq {a v : Tag} (h : upper p a = some v) :
    value d a < 2^64 ∧ value d a / 2^32 = value d v := by
  unfold upper at h
  split at h
  next left i =>
    cases h
    cases left <;> exact ⟨chunk_lt ..,chunk_high ..⟩
  next i j =>
    refine ⟨acc_lt _ _ _ _,?_⟩
    split at h
    next e =>
      cases h
      rw [value,value, word_z_step i d.bound (by omega),ite_eq_right (by omega),
        show p.n-1 = j by omega]
    · cases h; rfl
  · contradiction

/-- Other old words come from low halves one column to the right. -/
def lower (p : Shape) : Tag → Option Tag
  | .pair left i => some (if left then .lhs (2*i) else .digit (2*i))
  | .raw j => if j < p.n then some (.digit j) else none
  | .cell i (j+1) => if j+1 < p.n then some (.old (i+1) j) else none
  | _ => none

theorem lower_eq {a v : Tag} (h : lower p a = some v) :
    value d a % 2^32 = value d v := by
  unfold lower at h
  split at h
  next left i => cases h; cases left <;> exact chunk_low ..
  · split at h
    next ok => cases h; exact d.low _ ok
    · contradiction
  next i j =>
    split at h
    next ok =>
      cases h
      rw [value,value,word_z_step i d.bound (by omega),ite_eq_left ok]
    · contradiction
  · contradiction

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Mac
