import SigabaNeoStd.Lattices.GPU.Runtime.Digits

/-! Comparison of arbitrary nonnegative integers. A launch compares the
most significant chunk of every element in the batch. Only equal chunks
defer to the lower part. -/

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX SigabaNeo.Fixed PtxSym
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

open Checked (Page)
open Digits (digit row column)

namespace Order
def base : ℕ := 2^64

theorem split_lt (x y : ℕ) {b : ℕ} (_hb : 0 < b) :
    (if x/b = y/b then decide (x%b < y%b) else decide (x/b < y/b)) = decide (x < y) := by
  by_cases e : x/b = y/b
  · rw [ite_eq_left e]
    have ex := Nat.div_add_mod' x b
    have ey := Nat.div_add_mod' y b
    rw [e] at ex
    exact decide_eq_decide.mpr (by omega)
  · rw [ite_eq_right e]
    apply decide_eq_decide.mpr
    exact ⟨Nat.lt_of_div_lt_div,fun h => lt_of_le_of_ne (Nat.div_le_div_right h.le) e⟩

theorem part (x y b c : ℕ) (h : 0 < b) :
    (if x/b%c = y/b%c then decide (x%b < y%b) else decide (x/b%c < y/b%c)) =
      decide (x%(b*c) < y%(b*c)) := by
  simpa only [Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod] using
    split_lt (x%(b*c)) (y%(b*c)) h

def words (n t : ℕ) (x : ℕ → ℕ) (k : ℕ) : UInt64 :=
  UInt64.ofNat (x (k%n) / base^(t-1-k/n))

variable {n t : ℕ}

theorem words_at (x : ℕ → ℕ) {i : ℕ} (hi : i < n) (j : ℕ) :
    (words n t x (j*n+i)).toNat = digit base (x i) (t-1-j) := by
  rw [words,column _ hi,row _ hi,UInt64.toNat_ofNat']; rfl

theorem compare_bit (a b r : UInt64) :
    decide ((if a = b then r else if a.toNat < b.toNat then 1 else 0) = 1) =
      if a.toNat = b.toNat then decide (r = 1) else decide (a.toNat < b.toNat) := by
  simp only [UInt64.toNat_inj]
  split
  · rfl
  · split <;> simp_all

theorem suffix_lt (x y : ℕ → ℕ) {i : ℕ} (hi : i < n) (k j : ℕ) (e : j+k = t) :
    decide (Wide.less n (words n t x) (words n t y) i k j = 1) =
      decide (x i % base^k < y i % base^k) := by
  induction k generalizing j with
  | zero => simp [Wide.less,Nat.mod_one]
  | succ k ih =>
    have rel := part (x i) (y i) (base^k) base (pow_pos (by decide) _)
    rw [pow_succ,← rel,Wide.less]
    have w : t-1-j = k := by omega
    rw [compare_bit,words_at _ hi,words_at _ hi,w,ih (j+1) (by omega)]; rfl

variable {l : List Artifact} (h : HasImages l)

/-- Stage each operand once per page. All limbs and their bytes share
the same integer, including when reading a Gaussian comparison field. -/
def chunk (n : ℕ) (ht : Size t) (x y : ℕ → ℕ) : Checked l (ℕ → Bool) :=
  Checked.tabulate n (parallel t) ht.parallel_size.pos fun j =>
    ((Tile.compare (Size.page j ht.parallel_size) ht
      (words j.size t (Arrays.memo j.size (fun i => x (j.start+i))).get)
      (words j.size t (Arrays.memo j.size (fun i => y (j.start+i))).get)).submit h.compare).map
      fun out i => decide (out i = 1)

theorem value_chunk (ht : Size t) (x y : ℕ → ℕ) {i : ℕ} (hi : i < n) :
    (chunk h n ht x y).value i = decide (x i % base^t < y i % base^t) := by
  apply Checked.value_tabulate (v := fun i => decide (x i % base^t < y i % base^t)) _ hi
  intro j k hk
  simp only [Checked.value_map,Launch.value _ _ hk,Arrays.memo_eq,Wide.compareWords,
    Tile.shape_count,Tile.shape_width]
  exact suffix_lt _ _ hk _ _ (Nat.zero_add _)

def high (k : ℕ) (x : ℕ → ℕ) (i : ℕ) := x i / base^k

def test (n t : ℕ) (x y : ℕ → ℕ) : Checked l (ℕ → Bool) :=
  if z : t = 0 then .pure (fun _ => false)
  else if e : t ≤ capacity then chunk h n ⟨Nat.pos_of_ne_zero z,e⟩ x y
  else
    let k := t-capacity
    let a := high k x
    let b := high k y
    (chunk h n (t := capacity) ⟨capacity_pos,le_rfl⟩ a b).bind fun gt =>
      (test n k x y).map fun lt i =>
        if a i%base^capacity = b i%base^capacity then lt i else gt i
termination_by t
decreasing_by exact Nat.sub_lt (Nat.pos_of_ne_zero z) capacity_pos

theorem value_test (t : ℕ) (x y : ℕ → ℕ) {i : ℕ} (hi : i < n) :
    (test h n t x y).value i = decide (x i%base^t < y i%base^t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rw [test]
    split
    · subst t; simp [Nat.mod_one]
    · split
      · exact value_chunk _ _ _ _ hi
      · rename_i z e
        have hk := Nat.sub_lt (Nat.pos_of_ne_zero z) capacity_pos
        have eq : base^t = base^(t-capacity) * base^capacity := by
          rw [← pow_add,Nat.sub_add_cancel (by omega)]
        simp only [Checked.value_bind,Checked.value_map,value_chunk _ _ _ _ hi,
          ih _ hk,high]
        rw [eq]
        exact part _ _ _ _ (pow_pos (by decide) _)

def lt (n bits : ℕ) (x y : ℕ → ℕ) : Checked l (ℕ → Bool) :=
  test h n (Digits.width bits 64) x y

theorem value_lt (bits : ℕ) (x y : ℕ → ℕ) {i : ℕ} (hi : i < n)
    (hx : x i < 2^bits) (hy : y i < 2^bits) :
    (lt h n bits x y).value i = decide (x i < y i) := by
  have fit : 2^bits ≤ base^Digits.width bits 64 := Digits.enough bits (by decide)
  rw [lt,value_test _ _ _ _ hi,Nat.mod_eq_of_lt (hx.trans_le fit),Nat.mod_eq_of_lt (hy.trans_le fit)]

end Order
end SigabaNeo.Lattices.GPU.Runtime
