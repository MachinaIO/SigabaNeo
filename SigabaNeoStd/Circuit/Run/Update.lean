import SigabaNeoStd.Circuit.Run

/-! # Writing a contiguous range of an indexed family -/

namespace SigabaNeo.Circuit.Run

/-- `f` with `g 0, …, g (n − 1)` written at `o, …, o + n − 1`. -/
def upd {α : Type*} (f : ℕ → α) (o n : ℕ) (g : ℕ → α) : ℕ → α :=
  fun r => if o ≤ r ∧ r < o + n then g (r - o) else f r

theorem upd_at {α : Type*} {f g : ℕ → α} {o n r : ℕ} (h1 : o ≤ r) (h2 : r < o + n) :
    upd f o n g r = g (r - o) := by simp [upd, h1, h2]

theorem upd_of_not_mem {α : Type*} {f g : ℕ → α} {o n r : ℕ} (h : ¬ (o ≤ r ∧ r < o + n)) :
    upd f o n g r = f r := by simp [upd, h]

theorem upd_in {α : Type*} (f g : ℕ → α) {o n c : ℕ} (hc : c < n) : upd f o n g (o + c) = g c := by
  simp [upd, hc]

theorem upd_out {α : Type*} (f g : ℕ → α) {o n r : ℕ} (hr : r < o ∨ o + n ≤ r) :
    upd f o n g r = f r := by
  unfold upd
  split_ifs with h
  · omega
  · rfl

theorem upd_lt {α : Type*} {f g : ℕ → α} {o n r : ℕ} (h : r < o) : upd f o n g r = f r := by
  exact upd_out _ _ (by omega)

theorem upd_ge {α : Type*} {f g : ℕ → α} {o n r : ℕ} (h : o + n ≤ r) : upd f o n g r = f r := by
  exact upd_out _ _ (by omega)

theorem upd_all {α : Type*} (f g : ℕ → α) (n : ℕ) {r : ℕ} (hr : r < n) :
    upd f 0 n g r = g r := by
  rw [upd_at (Nat.zero_le _) (by omega), Nat.sub_zero]

/-- The iterates of a family of maps. -/
def iterN {α : Type} (g : ℕ → α → α) (a : α) : ℕ → α
  | 0 => a
  | n + 1 => g n (iterN g a n)

theorem foldl_iterN {α : Type} (g : ℕ → α → α) (a : α) :
    ∀ n : ℕ, Fin.foldl n (fun z (i : Fin n) => g i.val z) a = iterN g a n
  | 0 => by simp [iterN]
  | n + 1 => by
    rw [Fin.foldl_succ_last]
    simp only [Fin.val_castSucc, Fin.val_last, iterN]
    rw [foldl_iterN g a n]

/-! ### Loops writing disjoint blocks -/

/-- **A loop whose round `t` writes the block `In t`** (disjoint blocks): if round `t`, run on a
function that agrees with `F0` outside the blocks of the earlier rounds, writes `V t` on its block
and nothing else, the loop ends with `V t` on block `t` and `F0` elsewhere. -/
theorem foldl_blocks {α : Type*} (In : ℕ → ℕ → Prop) (V : ℕ → ℕ → α) (F0 : ℕ → α)
    (step : ℕ → (ℕ → α) → (ℕ → α)) (T : ℕ)
    (hdisj : ∀ t < T, ∀ t' < T, ∀ r, In t r → In t' r → t = t')
    (hstep : ∀ t < T, ∀ F : ℕ → α, (∀ r, (∀ t' < t, ¬ In t' r) → F r = F0 r) →
      (∀ r, ¬ In t r → step t F r = F r) ∧ (∀ r, In t r → step t F r = V t r)) :
    (∀ r, (∀ t < T, ¬ In t r) → (List.range T).foldl (fun F t => step t F) F0 r = F0 r) ∧
      (∀ t < T, ∀ r, In t r → (List.range T).foldl (fun F t => step t F) F0 r = V t r) := by
  induction T with
  | zero => exact ⟨fun r _ => rfl, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  | succ T ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun t ht t' ht' => hdisj t (Nat.lt_succ_of_lt ht) t' (Nat.lt_succ_of_lt ht'))
      fun t ht => hstep t (Nat.lt_succ_of_lt ht)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hs1, hs2⟩ := hstep T (Nat.lt_succ_self T) _ ih1
    refine ⟨fun r hr => ?_, fun t ht r hin => ?_⟩
    · rw [hs1 r (hr T (Nat.lt_succ_self T))]
      exact ih1 r fun t ht => hr t (Nat.lt_succ_of_lt ht)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · rw [hs1 r fun h => absurd (hdisj _ (Nat.lt_succ_of_lt ht) _ (Nat.lt_succ_self T) _ hin h) (by omega)]
        exact ih2 t ht r hin
      · exact hs2 r hin

/-! ### Blocks of rows -/

theorem blk_lt {n k c : ℕ} (hc : c < n) {k' : ℕ} (h : k' * n ≤ k * n + c) : k' ≤ k := by
  by_contra h'
  have : (k + 1) * n ≤ k' * n := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at this
  omega

theorem blk_gt {n k c : ℕ} {k' : ℕ} (h : k * n + c < k' * n + n) : k ≤ k' := by
  by_contra h'
  have : (k' + 1) * n ≤ k * n := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at this
  omega

/-- A position in block `k` (`c < n`) is in block `k'` only for `k' = k`. -/
theorem blk_eq {n k c k' : ℕ} (hc : c < n) (h1 : k' * n ≤ k * n + c) (h2 : k * n + c < k' * n + n) :
    k' = k :=
  le_antisymm (blk_lt hc h1) (blk_gt h2)

theorem blk_in {o n t t' r : ℕ} (h1 : o + t * n ≤ r) (h2 : r < o + t * n + n) (h1' : o + t' * n ≤ r)
    (h2' : r < o + t' * n + n) : t = t' := by
  have := blk_eq (n := n) (k := t) (c := r - o - t * n) (k' := t') (by omega) (by omega) (by omega)
  omega

theorem blk_before {o n t t' : ℕ} (h : t' < t) : o + t' * n + n ≤ o + t * n := by
  have : (t' + 1) * n ≤ t * n := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at this
  omega

end SigabaNeo.Circuit.Run
