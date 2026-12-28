import PE.ExpLUT.RunEncDefs

/-!
# Index lists for the words of `enc`

A list `E` of indices with a position map `pos` such that `E.map pos = range n` ("an index list
of length `n`") lets a list of `n` values computed position by position (`(range n).map h`) be
compared with a list built over `E` (`E.map f`): `map_range_idx`. The values at the positions are
read back with `getD_idx`. Index lists of the gadget columns (`cols_idx`), of the columns of `B`
(`bcols_idx`), of the helpers (`jhs_idx`) and of products (`prod_idx`).

Also: `foldl_blocks`, the result of a loop whose rounds write disjoint blocks.
-/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun

open SigabaNeo SigabaNeo.Lattices Dim

/-! ### Index lists -/

theorem range_mul (a b : ℕ) :
    List.range (a * b) = (List.range a).flatMap fun i => (List.range b).map fun j => i * b + j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, List.range_add, ih, List.range_succ, List.flatMap_append]
    simp

theorem prod_idx {α β : Type} {A : List α} {B : List β} {pa : α → ℕ} {pb : β → ℕ} {na nb n : ℕ}
    (hA : A.map pa = List.range na) (hB : B.map pb = List.range nb) (hn : n = na * nb) :
    (A ×ˢ B).map (fun x => pa x.1 * nb + pb x.2) = List.range n := by
  subst hn
  rw [range_mul, ← hA, List.flatMap_map]
  refine (flatMap_product A B (fun a b => pa a * nb + pb b)).symm.trans ?_
  congr 1
  funext a
  rw [← hB, List.map_map]
  rfl

theorem fins_idx (n : ℕ) : (fins n).map Fin.val = List.range n := List.map_coe_finRange_eq_range

theorem map_range_idx {ι α : Type} {E : List ι} {pos : ι → ℕ} {n : ℕ} (hE : E.map pos = List.range n)
    (h : ℕ → α) : (List.range n).map h = E.map fun x => h (pos x) := by
  rw [← hE, List.map_map]
  rfl

theorem getD_idx {ι α : Type} {E : List ι} {pos : ι → ℕ} {n : ℕ} (hE : E.map pos = List.range n)
    (f : ι → α) (d : α) {x : ι} (hx : x ∈ E) : (E.map f).getD (pos x) d = f x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hp : pos E[i] = i := by
    have h1 : (E.map pos)[i]'(by simpa using hi) = (List.range n)[i]'(by
      rw [← hE]; simpa using hi) := by simp only [hE]
    simpa using h1
  rw [hp, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]

theorem length_idx {ι : Type} {E : List ι} {pos : ι → ℕ} {n : ℕ} (hE : E.map pos = List.range n) :
    E.length = n := by
  have := congrArg List.length hE
  simpa using this

/-- The position `r K + i` of a gadget column. -/
def colIdx (K : ℕ) (c : Col K) : ℕ := (c.1 : ℕ) * K + c.2

theorem cols_idx (K : ℕ) : (cols K).map (colIdx K) = List.range (2 * K) := by
  rw [cols_eq]
  exact prod_idx (fins_idx 2) (fins_idx K) rfl

theorem colIdx_lt {K : ℕ} (c : Col K) : colIdx K c < 2 * K := by
  have h1 := c.1.isLt
  have h2 := c.2.isLt
  unfold colIdx
  nlinarith

theorem colIdx_div {K : ℕ} (c : Col K) : colIdx K c / K = c.1 := by
  have h2 := c.2.isLt
  unfold colIdx
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h2, Nat.zero_add]

theorem colIdx_mod {K : ℕ} (c : Col K) : colIdx K c % K = c.2 := by
  have h2 := c.2.isLt
  unfold colIdx
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]

/-- The position of a column of `B`. -/
def bpos (m K : ℕ) : BCol (Fin m) K → ℕ := Sum.elim (fun w => w) (fun c => m + c)

theorem bcols_idx (m K : ℕ) : (bcolsOf m K).map (bpos m K) = List.range (m + K) := by
  rw [List.range_add, bcolsOf, List.map_append, List.map_map, List.map_map, ← fins_idx, ← fins_idx,
    List.map_map]
  rfl

theorem bpos_lt {m K : ℕ} (c : BCol (Fin m) K) : bpos m K c < m + K := by
  rcases c with w | c
  · exact Nat.lt_of_lt_of_le w.isLt (Nat.le_add_right _ _)
  · show m + c < m + K
    have := c.isLt; omega

/-- The position `2 t + s` of the helper `(t, s)`. -/
def jpos (b : ℕ) (k : Fin b × Fin 2) : ℕ := 2 * k.1 + k.2

theorem jhs_idx (D : Dims) : (jhs D).map (jpos D.b) = List.range (2 * D.b) := by
  rw [jhs_eq, Nat.mul_comm]
  rw [← prod_idx (fins_idx D.b) (fins_idx 2) rfl]
  congr 1
  funext k
  simp [jpos, Nat.mul_comm]

theorem mem_cols {K : ℕ} (c : Col K) : c ∈ cols K := by
  rw [cols_eq]; exact List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩

theorem mem_fins {n : ℕ} (i : Fin n) : i ∈ fins n := List.mem_finRange _

theorem mem_jhs {D : Dims} (k : Jh D) : k ∈ jhs D := by
  rw [jhs_eq]; exact List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩

theorem mem_bcols {m K : ℕ} (c : BCol (Fin m) K) : c ∈ bcolsOf m K := by
  rcases c with w | c <;> simp [bcolsOf]

/-! ### `List.getD` on appends -/

theorem getD_append_left' {α : Type} (A B : List α) (d : α) {i : ℕ} (h : i < A.length) :
    (A ++ B).getD i d = A.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' {α : Type} (A B : List α) (d : α) {i j : ℕ} (h : i = A.length + j) :
    (A ++ B).getD i d = B.getD j d := by
  subst h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-! ### Writes -/

theorem upd_in {α : Type*} (f g : ℕ → α) {o n c : ℕ} (hc : c < n) : upd f o n g (o + c) = g c := by
  simp [upd, hc]

theorem upd_out {α : Type*} (f g : ℕ → α) {o n r : ℕ} (hr : r < o ∨ o + n ≤ r) :
    upd f o n g r = f r := by
  unfold upd
  split_ifs with h
  · omega
  · rfl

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

end AdvancedCryptography.ExpLUT.Arch.EncRun
