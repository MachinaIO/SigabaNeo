import SigabaNeoStd.GPU.Lachesis.Model.Syntax
import SigabaNeoStd.Lattices.GPU.Trapdoor.Planes

/-!
# Signed reductions in the proposal test

Each shuffle transfers the low and high 64-bit halves of one signed
integer. Out-of-range sources return the executing lane's own word.
The range argument covers every lane, including results discarded by
warp zero. The decision block reads one pair of partial words per tile.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Reduction

open Finset

/-- Reconstructing a signed value across a shuffle or a partial buffer. -/
def transfer (x : ℤ) : ℤ :=
  (x % 2^64 + 2^64 * (x / 2^64 % 2^64)).bmod (2^128)

theorem transfer_eq {x : ℤ} (h : |x| < 2^127) : transfer x = x := by
  have he : x % 2^64 + 2^64 * (x / 2^64 % 2^64) = x % 2^128 := by omega
  rw [transfer, he]
  change (x % ((2^128 : ℕ) : ℤ)).bmod (2^128) = _
  rw [Int.emod_bmod]
  rw [abs_lt] at h
  apply Int.bmod_eq_of_le <;> omega

theorem source (i d : ℕ) :
    (Lachesis.shflSrc .down i d 31).1 =
      if i + d%32 < 32 then i + d%32 else i := by
  simp only [Lachesis.shflSrc, show 31 / 256 % 32 = 0 by decide, Nat.and_zero, Nat.zero_or,
    show 31%32 &&& (31-0) = 31 by decide, decide_eq_true_eq]
  split_ifs <;> simp only <;> omega

def next (d : ℕ) (x : ℕ → ℤ) (i : ℕ) :=
  x i + transfer (x (Lachesis.shflSrc .down i d 31).1)

/-- Five rounds for the full warp, three for the eight warp sums. -/
def warp : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, x => x
  | n+1, x => warp n (next (2^n) x)

variable {n : ℕ} {B : ℤ} {x : ℕ → ℤ}

theorem next_bound (d : ℕ) (hb : B < 2^127) (hx : ∀ i < 32, |x i| ≤ B) (i) (hi : i < 32) :
    |next d x i| ≤ B*2 := by
  have he := hx (if i + d%32 < 32 then i + d%32 else i) (by split <;> omega)
  rw [next, source, transfer_eq (he.trans_lt hb), mul_two]
  exact (abs_add_le _ _).trans (add_le_add (hx i hi) he)

/-- The lane value after all remaining rounds is bounded even for lanes
outside the subset contributing to the reported answer. -/
theorem warp_bound (hb : B*2^n < 2^127) (hx : ∀ i < 32, |x i| ≤ B) (i) (hi : i < 32) :
    |warp n x i| ≤ B*2^n := by
  induction n generalizing B x with
  | zero => simpa [warp] using hx i hi
  | succ n ih =>
    have hB : B < 2^127 :=
      lt_of_le_of_lt (le_mul_of_one_le_right ((abs_nonneg _).trans (hx 0 (by decide)))
        (one_le_pow₀ (by norm_num))) hb
    rw [pow_succ', ← mul_assoc] at hb ⊢
    exact ih hb (next_bound _ hB hx)

/-- Lanes whose entire subtree fits within the warp get the corresponding
interval sum. This includes lane zero of both calls. -/
theorem warp_eq (hb : B*2^n < 2^127) (hx : ∀ i < 32, |x i| ≤ B)
    (i) (hi : i + 2^n ≤ 32) :
    warp n x i = ∑ j ∈ range (2^n), x (i+j) := by
  induction n generalizing B x with
  | zero => simp [warp]
  | succ n ih =>
    have hB : B < 2^127 :=
      lt_of_le_of_lt (le_mul_of_one_le_right ((abs_nonneg _).trans (hx 0 (by decide)))
        (one_le_pow₀ (by norm_num))) hb
    rw [pow_succ', ← mul_assoc] at hb
    rw [pow_succ', two_mul] at hi
    have hp : i + 2^n ≤ 32 := (Nat.add_le_add_left (Nat.le_add_right _ _) i).trans hi
    rw [warp, ih hb (next_bound _ hB hx) hp, pow_succ', two_mul, sum_range_add,
      ← sum_add_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' := mem_range.mp hj
    have hsize : 2^n < 32 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by positivity : 0 < 2^n))
      ((Nat.le_add_left _ i).trans hi)
    rw [next, source, Nat.mod_eq_of_lt hsize, ite_eq_left (by omega : i+j+2^n < 32),
      transfer_eq ((hx _ (by omega)).trans_lt hB), show i+j+2^n = i+(2^n+j) by omega]

private theorem chunks (f : ℕ → ℤ) (m k : ℕ) :
    ∑ i ∈ range m, ∑ j ∈ range k, f (i*k+j) = ∑ i ∈ range (m*k), f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

def totals (x : ℕ → ℤ) (t : ℕ) : ℤ :=
  if t < 8 then warp 5 (fun i ↦ x (t*32+i)) 0 else 0

def block (x : ℕ → ℤ) : ℤ := warp 3 (totals x) 0

theorem totals_bound (h : 0 ≤ B) (hb : B*256 < 2^127) (hx : ∀ i < 256, |x i| ≤ B)
    (t) (_ : t < 32) : |totals x t| ≤ B*32 := by
  unfold totals
  split
  · exact warp_bound (B := B) (by norm_num; omega) (fun i hi ↦ hx _ (by omega)) _ (by decide)
  · rw [abs_zero]
    omega

theorem block_bound (h : 0 ≤ B) (hb : B*256 < 2^127) (hx : ∀ i < 256, |x i| ≤ B) :
    |block x| ≤ B*256 := by
  have he := warp_bound (n := 3) (by norm_num; omega) (totals_bound h hb hx) 0 (by decide)
  simpa only [block, mul_assoc, show (32:ℤ)*2^3 = 256 by decide] using he

theorem block_eq (h : 0 ≤ B) (hb : B*256 < 2^127) (hx : ∀ i < 256, |x i| ≤ B) :
    block x = ∑ i ∈ range 256, x i := by
  rw [block, warp_eq (by norm_num; omega) (totals_bound h hb hx) 0 (by decide)]
  refine Eq.trans ?_ (chunks x 8 32)
  refine sum_congr rfl fun t ht ↦ ?_
  have ht' : t < 8 := mem_range.mp ht
  rw [Nat.zero_add, totals, ite_eq_left ht', warp_eq (B := B) (by norm_num; omega)
    (fun i hi ↦ hx _ (by omega)) 0 (by decide)]
  simp

/-- Buffer layout of the two successive launches. The physical sizes have
no partial final tile. Padding makes the algebra also apply to shorter vectors. -/
def get (x : Fin n → ℤ) (i : ℕ) := if h : i < n then x ⟨i,h⟩ else 0

def tileCount (n : ℕ) := (n+255)/256

def pairSum (x : Fin n → ℤ) (t : ℕ) :=
  if t < tileCount n then transfer (block fun j ↦ get x (t*256+j)) else 0

def sum (x : Fin n → ℤ) : ℤ := block (pairSum x)

theorem get_lt {v : Fin n → ℤ} (hv : ∀ i, |v i| ≤ 2^100) (i) : |get v i| ≤ 2^100 := by
  unfold get
  split
  · exact hv _
  · norm_num

theorem partial_eq {v : Fin n → ℤ} (hv : ∀ i, |v i| ≤ 2^100) (t) :
    pairSum v t = ∑ j ∈ range 256, get v (t*256+j) := by
  unfold pairSum
  split
  · have h (i) (_ : i < 256) := get_lt hv (t*256+i)
    rw [transfer_eq ((block_bound (by norm_num) (by norm_num) h).trans_lt (by decide)),
      block_eq (by norm_num) (by norm_num) h]
  · rename_i h
    unfold tileCount at h
    exact (sum_eq_zero fun j _ ↦ dite_eq_right (by omega : ¬ t*256+j < n)).symm

theorem partial_bound {v : Fin n → ℤ} (hv : ∀ i, |v i| ≤ 2^100) (t) :
    |pairSum v t| ≤ 2^108 := by
  rw [partial_eq hv]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum fun j _ ↦ get_lt hv (t*256+j)).trans_eq (by norm_num)

theorem sum_eq {v : Fin n → ℤ} (hn : n ≤ 2^16) (hv : ∀ i, |v i| ≤ 2^100) :
    sum v = ∑ i, v i := by
  rw [sum, block_eq (by norm_num) (by norm_num) (fun i _ ↦ partial_bound hv i)]
  simp_rw [partial_eq hv]
  rw [chunks, ← sum_subset (range_subset_range.mpr (show n ≤ 256*256 by omega))
    (fun i _ hi ↦ dite_eq_right (by simpa using hi : ¬ i < n)),
    ← Fin.sum_univ_eq_sum_range (get v)]
  exact sum_congr rfl fun i _ ↦ dite_eq_left i.isLt

/-- A permutation from the contiguous polynomial order to the order of
the flattened Gram matrix leaves the decision sum unchanged. -/
theorem sum_order {m : ℕ} (e : Fin m ≃ Fin n) (v : Fin n → ℤ) (hm : m ≤ 2^16)
    (hv : ∀ i, |v i| ≤ 2^100) : sum (v ∘ e) = ∑ i, v i := by
  exact (sum_eq (v := v ∘ e) hm (fun i ↦ hv (e i))).trans (e.sum_comp v)

theorem profile_tiles (w : ℕ) (hw : w ≤ 60) :
    tileCount (w*1024) = w*1024/256 ∧ tileCount (w*1024) ≤ 256 := by
  unfold tileCount
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Reduction
