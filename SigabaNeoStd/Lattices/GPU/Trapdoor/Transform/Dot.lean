import SigabaNeoStd.Lattices.GPU.Barrett
import Mathlib.Data.Nat.Size
import Mathlib.Data.ZMod.Basic

/-! # One coefficient of the raw CUDA matrix product

The four thread rows accumulate disjoint strides. Depending on the modulus,
the kernel reduces each product separately or flushes a 128-bit accumulator
after 3, 15 or 63 products. The carry at the start of the next batch is
included in the bound. The number of flushes is unrestricted.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Transform.Dot

open Finset

/-! ## Word arithmetic -/

/-- `add_mod_u64`: the wrapped 64-bit sum, corrected when it wrapped or reached `p`. -/
def addMod64 (a b p : ℕ) : ℕ :=
  let s := (a + b) % 2 ^ 64
  if s < a ∨ p ≤ s then (s + 2 ^ 64 - p) % 2 ^ 64 else s

/-- `mul_mod_u64`: the 128-bit product reduced using the per-limb reciprocal. -/
def mulMod64 (a b p : ℕ) : ℕ := Barrett.reduce (a * b) p

/-- `raw_wide_mod`: a 64-bit reduction when the high word is zero, else a 128-bit one. -/
def wideMod (v p : ℕ) : ℕ :=
  if v / 2 ^ 64 % 2 ^ 64 = 0 then (if v % 2 ^ 64 < p then v % 2 ^ 64 else v % 2 ^ 64 % p)
  else Barrett.reduce v p

/-- The `batch` constant of the kernel, from `bits = 64 - __clzll(modulus)`. -/
def batch (p : ℕ) : ℕ :=
  let bits := Nat.size p
  let headroom := if bits ≤ 63 then 128 - 2 * bits else 0
  if 6 ≤ headroom then 63 else if headroom ≠ 0 then 2 ^ headroom - 1 else 0

/-- `add_mod_u64` is exact for canonical operands and every 64-bit modulus, including
the case where the 64-bit sum wraps. -/
theorem addMod64_eq {a b p : ℕ} (hp : p ≤ 2 ^ 64) (ha : a < p) (hb : b < p) :
    addMod64 a b p = (a + b) % p := by
  have e : (a + b) % p = if a + b < p then a + b else a + b - p := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (not_lt.mp h), Nat.mod_eq_of_lt (by omega)]
  rw [e, addMod64]
  norm_num only at hp ⊢
  split_ifs <;> omega

/-- `raw_wide_mod` is the residue of every 128-bit value, whichever branch it takes. -/
theorem wideMod_eq {v p : ℕ} (hp : 0 < p) (hv : v < 2 ^ 128) : wideMod v p = v % p := by
  unfold wideMod
  split_ifs with h1 h2
  · have : v % 2 ^ 64 = v := by norm_num only at hv h1 ⊢; omega
    rw [this] at h2 ⊢
    exact (Nat.mod_eq_of_lt h2).symm
  · have : v % 2 ^ 64 = v := by norm_num only at hv h1 ⊢; omega
    rw [this]
  · exact Barrett.reduce_eq hp hv

/-- The extra term accounts for the reduced carry. -/
theorem batch_bound {p : ℕ} (hp : p < 2^64) : (batch p + 1) * p^2 ≤ 2^128 := by
  let n := Nat.size p
  have hn : n ≤ 64 := Nat.size_le.mpr hp
  have room : (if n ≤ 63 then 128 - 2*n else 0) = 128 - 2*n := by split <;> omega
  have count : batch p + 1 ≤ 2^(128 - 2*n) := by
    unfold batch
    dsimp only
    rw [room]
    split
    · rename_i h
      exact Nat.pow_le_pow_right (by decide : 0 < 2) h
    split
    · have : 0 < (2:ℕ)^(128 - 2*n) := by positivity
      omega
    · exact Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ 2^(128-2*n) * ((2^n)^2) := Nat.mul_le_mul count
      (Nat.pow_le_pow_left (Nat.lt_size_self p).le 2)
    _ = 2^128 := by rw [← pow_mul,← pow_add,show 128-2*n+n*2=128 by omega]

/-! ## One slice -/

/-- The gathered operand, read only at the indices below `m` that the loop visits. -/
def gather {m : ℕ} (x : Fin m → ℕ) (j : ℕ) : ℕ := if h : j < m then x ⟨j, h⟩ else 0

/-- The product the loop adds at index `j`, and zero past the loop bound. -/
def term (u v : ℕ → ℕ) (m j : ℕ) : ℕ := if j < m then u j * v j else 0

/-- The loop `for (inner = i; inner < m; inner += 4)` with state `(sum, wide)` and the
counter `pending`. The first argument bounds the number of iterations. -/
def loop (p B : ℕ) (u v : ℕ → ℕ) (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, s, w, _ => (s, w)
  | f + 1, i, s, w, pd =>
    if i < m then
      if B = 0 then loop p B u v m f (i + 4) (addMod64 s (mulMod64 (u i) (v i) p) p) w pd
      else if pd + 1 = B then
        loop p B u v m f (i + 4) s (wideMod ((w + u i * v i) % 2 ^ 128) p) 0
      else loop p B u v m f (i + 4) s ((w + u i * v i) % 2 ^ 128) (pd + 1)
    else (s, w)

def flush (p B : ℕ) (v : ℕ × ℕ) : ℕ :=
  if B ≠ 0 then wideMod v.2 p % 2 ^ 64 else v.1

/-- The 64-bit partial sum that thread row `t` stores. -/
def slice (p : ℕ) {m : ℕ} (x y : Fin m → ℕ) (t : ℕ) : ℕ :=
  flush p (batch p) (loop p (batch p) (gather x) (gather y) m m t 0 0 0)

variable {p m B : ℕ}

theorem loop_eq (hp : 0 < p) (hp' : p < 2^64) (hb : (B+1)*p^2 ≤ 2^128)
    {u v : ℕ → ℕ} (hu : ∀ i, u i < p) (hv : ∀ i, v i < p) :
    ∀ f i s w pd, s < p → (B ≠ 0 → pd < B ∧ w < (pd+1)*p^2) →
      flush p B (loop p B u v m f i s w pd) =
        ((if B = 0 then s else w) + ∑ k ∈ range f, term u v m (i+4*k)) % p := by
  have base (s w pd : ℕ) (hs : s < p) (lim : B ≠ 0 → pd < B ∧ w < (pd+1)*p^2) :
      flush p B (s,w) = (if B = 0 then s else w) % p := by
    by_cases hz : B = 0
    · simp [flush,hz,Nat.mod_eq_of_lt hs]
    obtain ⟨lt,le⟩ := lim hz
    have hlt := le.trans_le ((Nat.mul_le_mul_right (p^2) (show pd+1 ≤ B+1 by omega)).trans hb)
    rw [flush,ite_eq_left hz,ite_eq_right hz,wideMod_eq hp hlt,Nat.mod_eq_of_lt ((Nat.mod_lt w hp).trans hp')]
  intro f
  induction f with
  | zero =>
    intro i s w pd hs lim
    rw [loop,sum_range_zero,Nat.add_zero]
    exact base _ _ _ hs lim
  | succ f ih =>
    intro i s w pd hs lim
    have e : ∑ k ∈ range (f+1), term u v m (i+4*k) =
        term u v m i + ∑ k ∈ range f, term u v m (i+4+4*k) := by
      rw [sum_range_succ',Nat.add_comm]
      simp only [Nat.mul_zero,Nat.add_zero]
      congr 1
      exact sum_congr rfl fun k _ => by rw [show i+4*(k+1)=i+4+4*k by ring]
    rw [loop,e,← Nat.add_assoc]
    by_cases lt : i < m
    · rw [ite_eq_left lt,term,ite_eq_left lt]
      have prod : u i * v i < p^2 := by rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt (hu i) (hv i)
      by_cases hz : B = 0
      · have red : mulMod64 (u i) (v i) p = u i * v i % p :=
          Barrett.reduce_eq hp (prod.trans_le (by rw [sq]; exact Nat.mul_le_mul hp'.le hp'.le))
        have can := Nat.mod_lt (u i * v i) hp
        rw [ite_eq_left hz,ite_eq_left hz,red,addMod64_eq hp'.le hs can,
          ih _ _ _ _ (Nat.mod_lt _ hp) (fun h => (h hz).elim),ite_eq_left hz,
          Nat.add_mod_mod,Nat.mod_add_mod]
      obtain ⟨hpd,hw⟩ := lim hz
      have sum : w + u i * v i < (pd+1+1)*p^2 := by
        rw [Nat.succ_mul]
        exact Nat.add_lt_add hw prod
      have wide := sum.trans_le ((Nat.mul_le_mul_right _ (show pd+1+1 ≤ B+1 by omega)).trans hb)
      rw [ite_eq_right hz,ite_eq_right hz,Nat.mod_eq_of_lt wide]
      by_cases full : pd+1 = B
      · have carry := (Nat.mod_lt (w+u i*v i) hp).trans_le (Nat.le_self_pow (by decide : 2 ≠ 0) p)
        rw [ite_eq_left full,wideMod_eq hp wide,ih _ _ _ _ hs
          (fun _ => ⟨by omega,by simpa using carry⟩),ite_eq_right hz,Nat.mod_add_mod]
      · rw [ite_eq_right full,ih _ _ _ _ hs (fun _ => ⟨by omega,sum⟩),ite_eq_right hz]
    · have zero : ∑ k ∈ range f, term u v m (i+4+4*k) = 0 :=
        sum_eq_zero fun k _ => by simp [term,show ¬i+4+4*k < m by omega]
      rw [ite_eq_right lt,zero,term,ite_eq_right lt,Nat.add_zero]
      exact base _ _ _ hs lim

theorem gather_lt {p m : ℕ} {x : Fin m → ℕ} (hp : 0 < p) (hx : ∀ j, x j < p) (j : ℕ) :
    gather x j < p := by
  unfold gather
  split_ifs
  exacts [hx _, hp]

theorem slice_eq {x y : Fin m → ℕ} (hp : 1 < p) (hp' : p < 2 ^ 64)
    (hx : ∀ j, x j < p) (hy : ∀ j, y j < p) (t : ℕ) :
    slice p x y t = (∑ k ∈ range m, term (gather x) (gather y) m (t + 4 * k)) % p := by
  have pos : 0 < p := by omega
  rw [slice,loop_eq pos hp' (batch_bound hp') (gather_lt pos hx) (gather_lt pos hy)
    _ _ _ _ _ pos (fun hn => ⟨by omega, by positivity⟩),ite_self,Nat.zero_add]

/-! ## The four slices and the addend -/

/-- The value stored without `accumulate`: thread row `0` folds the partial sums. -/
def product (p : ℕ) {m : ℕ} (x y : Fin m → ℕ) : ℕ :=
  addMod64 (addMod64 (addMod64 (slice p x y 0) (slice p x y 1) p) (slice p x y 2) p)
    (slice p x y 3) p

/-- The value stored with `accumulate`: the folded product plus the addend. -/
def run (p : ℕ) {m : ℕ} (x y : Fin m → ℕ) (a : ℕ) : ℕ := addMod64 (product p x y) a p

/-- The four strides of step `4` partition an initial segment. -/
theorem sum_strides (g : ℕ → ℕ) (n : ℕ) :
    ∑ t ∈ range 4, ∑ k ∈ range n, g (t + 4 * k) = ∑ j ∈ range (4 * n), g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by ring]
    simp only [sum_range_succ _ n, sum_add_distrib, ih, sum_range_succ _ (4 * n + 1 + 1 + 1),
      sum_range_succ _ (4 * n + 1 + 1), sum_range_succ _ (4 * n + 1), sum_range_succ _ (4 * n)]
    simp only [sum_range_succ, sum_range_zero, Nat.zero_add]
    ring_nf

/-- The products visited by the four slices are exactly the terms of the dot product. -/
theorem sum_slices {m : ℕ} (x y : Fin m → ℕ) :
    ∑ t ∈ range 4, ∑ k ∈ range m, term (gather x) (gather y) m (t + 4 * k)
      = ∑ j, x j * y j := by
  rw [sum_strides,
    ← sum_subset (range_subset_range.mpr (by omega : m ≤ 4 * m))
      (fun j _ hj => by simp only [term]; rw [ite_eq_right (by simpa using hj)]),
    ← Fin.sum_univ_eq_sum_range (fun j => term (gather x) (gather y) m j)]
  exact sum_congr rfl fun j _ => by simp [term, gather]

/-- The folded product is the canonical residue of the dot product. -/
theorem product_eq {p m : ℕ} {x y : Fin m → ℕ} (hp : 1 < p) (hp' : p < 2 ^ 64)
    (hx : ∀ j, x j < p) (hy : ∀ j, y j < p) :
    product p x y = (∑ j, x j * y j) % p := by
  have hp0 : 0 < p := by omega
  have h64 : p ≤ 2 ^ 64 := by omega
  have lt : ∀ n : ℕ, n % p < p := fun n => Nat.mod_lt _ hp0
  rw [← sum_slices]
  simp only [product, slice_eq hp hp' hx hy, sum_range_succ, sum_range_zero, Nat.zero_add]
  rw [addMod64_eq h64 (lt _) (lt _), addMod64_eq h64 (lt _) (lt _),
    addMod64_eq h64 (lt _) (lt _)]
  simp only [Nat.add_mod, Nat.mod_mod]

theorem product_lt {p m : ℕ} {x y : Fin m → ℕ} (hp : 1 < p) (hp' : p < 2 ^ 64)
    (hx : ∀ j, x j < p) (hy : ∀ j, y j < p) : product p x y < p := by
  rw [product_eq hp hp' hx hy]
  exact Nat.mod_lt _ (by omega)

/-- Over `ℕ` the stored word is the residue of the dot product plus the addend. -/
theorem run_eq_mod {p m : ℕ} {x y : Fin m → ℕ} {a : ℕ} (hp : 1 < p) (hp' : p < 2 ^ 64)
    (hx : ∀ j, x j < p) (hy : ∀ j, y j < p) (ha : a < p) :
    run p x y a = ((∑ j, x j * y j) + a) % p := by
  rw [run, addMod64_eq (by omega) (product_lt hp hp' hx hy) ha,
    product_eq hp hp' hx hy, Nat.mod_add_mod]

/-- The stored word is canonical. -/
theorem run_lt {p m : ℕ} {x y : Fin m → ℕ} {a : ℕ} (hp : 1 < p) (hp' : p < 2 ^ 64)
    (hx : ∀ j, x j < p) (hy : ∀ j, y j < p) (ha : a < p) :
    run p x y a < p := by
  rw [run_eq_mod hp hp' hx hy ha]
  exact Nat.mod_lt _ (by omega)

/-- The stored word is the dot product plus the addend in `ZMod p`. -/
theorem run_eq {p m : ℕ} {x y : Fin m → ℕ} {a : ℕ} (hp : 1 < p) (hp' : p < 2 ^ 64)
    (hx : ∀ j, x j < p) (hy : ∀ j, y j < p) (ha : a < p) :
    (run p x y a : ZMod p) = (∑ j, (x j : ZMod p) * y j) + a := by
  rw [run_eq_mod hp hp' hx hy ha, ZMod.natCast_mod]
  push_cast
  rfl

/-- Passing zero gives the same word as the path without `accumulate`. -/
theorem run_zero {p m : ℕ} {x y : Fin m → ℕ} (hp : 1 < p) (hp' : p < 2 ^ 64)
    (hx : ∀ j, x j < p) (hy : ∀ j, y j < p) :
    run p x y 0 = product p x y := by
  rw [run_eq_mod hp hp' hx hy (by omega), product_eq hp hp' hx hy, Nat.add_zero]

end SigabaNeo.Lattices.GPU.Trapdoor.Transform.Dot
