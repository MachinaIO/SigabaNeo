import Mathlib.Data.List.GetD
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! # Reading, counting and summing entries of fixed-length blocks -/

namespace SigabaNeo.Encode

/-! ### Uniform blocks -/

section Generic

variable {α β : Type*}

theorem length_flatMap_uniform (L : List β) {f : β → List α} {n : ℕ}
    (hf : ∀ x, (f x).length = n) : (L.flatMap f).length = L.length * n := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.flatMap_cons, hf, ih]; ring

/-- Entry `i n + j` of a concatenation of blocks of uniform length `n` is entry `j` of block
`i`. -/
theorem getD_flatMap_uniform (L : List β) {f : β → List α} {n : ℕ}
    (hf : ∀ x, (f x).length = n) (d : α) {i j : ℕ} (hi : i < L.length) (hj : j < n) :
    (L.flatMap f).getD (i * n + j) d = (f L[i]).getD j d := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x L ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      exact List.getD_append _ _ _ _ (by rw [hf]; exact hj)
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by rw [hf, Nat.succ_mul]; omega), hf,
        show (i + 1) * n + j - n = i * n + j by rw [Nat.succ_mul]; omega]
      simpa using ih (by simpa using hi)

theorem getD_fins_flatMap {m : ℕ} {f : Fin m → List α} {n : ℕ}
    (hf : ∀ x, (f x).length = n) (d : α) (i : Fin m) {j : ℕ} (hj : j < n) :
    ((List.finRange m).flatMap f).getD (i * n + j) d = (f i).getD j d := by
  rw [getD_flatMap_uniform _ hf d (by simp) hj]
  simp

/-- Skip a prefix of known length. -/
theorem getD_append_of {l₁ l₂ : List α} {o : ℕ} (h : l₁.length = o) (d : α) (r : ℕ) :
    (l₁ ++ l₂).getD (o + r) d = l₂.getD r d := by
  rw [List.getD_append_right _ _ _ _ (by omega)]
  congr 1; omega

theorem mul_add_le_mul {i m n : ℕ} (hi : i < m) : i * n + n ≤ m * n := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right n hi

theorem mul_add_lt_mul {i m j n : ℕ} (hi : i < m) (hj : j < n) : i * n + j < m * n := by
  exact (Nat.add_lt_add_left hj _).trans_le (mul_add_le_mul hi)

theorem div_mod_of {a b n : ℕ} (hb : b < n) : (a * n + b) / n = a ∧ (a * n + b) % n = b := by
  have hn : 0 < n := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem exists_blk {q T n : ℕ} (hq : q < T * n) : ∃ t < T, ∃ c < n, q = t * n + c := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hq
  refine ⟨q / n, ?_, q % n, Nat.mod_lt _ hn, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hn]; exact hq
  · rw [Nat.mul_comm]; exact (Nat.div_add_mod q n).symm

end Generic

/-- The pairs `(r, i)` in the order `r B + i`. -/
theorem getD_pairs_flatMap {β : Type*} (d : β) {A B L : ℕ} (g : Fin A × Fin B → List β)
    (hg : ∀ x, (g x).length = L) (r : Fin A) (i : Fin B) {j : ℕ} (hj : j < L) :
    (((List.finRange A).flatMap fun r => (List.finRange B).map fun i => (r, i)).flatMap g).getD
      ((r * B + i) * L + j) d = (g (r, i)).getD j d := by
  rw [List.flatMap_assoc]
  simp only [List.flatMap_map]
  rw [show ((r : ℕ) * B + i) * L + j = r * (B * L) + (i * L + j) by ring]
  rw [getD_fins_flatMap (n := B * L) (fun x => by
      rw [List.length_flatMap]; simp [hg, List.sum_replicate]) d r (mul_add_lt_mul i.isLt hj)]
  exact getD_fins_flatMap (fun x => hg _) d i hj

theorem getD_mid {α : Type*} (d : α) (l1 l2 l3 : List α) {n : ℕ} (h1 : l1.length = n) {q : ℕ}
    (hq : q < l2.length) : (l1 ++ l2 ++ l3).getD (n + q) d = l2.getD q d := by
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega)]
  congr 1; omega

theorem getD_map_lt {α β : Type*} (l : List α) (f : α → β) (d : β) {n : ℕ} (h : n < l.length) :
    (l.map f).getD n d = f l[n] := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]

theorem map_range_getD {α : Type*} (l : List α) (d : α) :
    (List.range l.length).map (fun r => l.getD r d) = l := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]

theorem getD_eq_zero_of_all {α : Type*} [Zero α] (l : List α) (h : ∀ y ∈ l, y = 0) (r : ℕ) :
    l.getD r 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases hr : l[r]? with
  | none => rfl
  | some y => exact h y (List.mem_of_getElem? hr)

theorem getD_finRange_map {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (i : Fin n) :
    ((List.finRange n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_range_map {α : Type} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- **Reindexing a sum along an index map.** If `e : α ≃ Fin n` has values `idx`, a sum over `α`
equals a sum over `range n` of any `g` agreeing with the summand along `idx`. -/
theorem sum_eq_range_of_equiv {α M : Type*} [Fintype α] [AddCommMonoid M] {n : ℕ} (e : α ≃ Fin n)
    {idx : α → ℕ} (he : ∀ x, (e x : ℕ) = idx x) (f : α → M) (g : ℕ → M)
    (h : ∀ x, g (idx x) = f x) : ∑ x, f x = ∑ u ∈ Finset.range n, g u := by
  rw [Finset.sum_range]
  exact Fintype.sum_equiv e _ _ (fun x => by rw [he, h])

theorem sum_range_mul {M : Type*} [AddCommMonoid M] (h : ℕ → M) (n : ℕ) :
    ∀ m, ∑ c ∈ Finset.range (m * n), h c = ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range n, h (a * n + b)
  | 0 => by simp
  | m + 1 => by
    rw [Nat.succ_mul, Finset.sum_range_add, sum_range_mul h n m, Finset.sum_range_succ]

end SigabaNeo.Encode
