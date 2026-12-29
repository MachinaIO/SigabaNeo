import PE.ExpLUT.RunKeyGenDefs

/-!
# Indices of the public key and of the key, for part C1 of `keyGen`

The entries of `mpkF`, `keyF` and `matF` at the positions that `keyMidC1` reads.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGC1

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim

theorem getD_flatMap_unif {α β : Type*} (l : List α) (g : α → List β) (L : ℕ)
    (hL : ∀ x, (g x).length = L) (d : β) {i j : ℕ} (hi : i < l.length) (hj : j < L) :
    (l.flatMap g).getD (i * L + j) d = (g l[i]).getD j d := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      exact List.getD_append _ _ _ _ (by rw [hL]; exact hj)
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by rw [hL]; nlinarith)]
      rw [show (i + 1) * L + j - (g x).length = i * L + j by rw [hL]; ring_nf; omega]
      exact ih (by simpa using hi)

theorem getD_map_lt {α β : Type*} (l : List α) (f : α → β) (d : β) {n : ℕ} (h : n < l.length) :
    (l.map f).getD n d = f l[n] := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]

theorem getD_append_lt {α : Type*} (l l' : List α) (d : α) {n : ℕ} (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := List.getD_append _ _ _ _ h

theorem getD_append_ge {α : Type*} (l l' : List α) (d : α) {n : ℕ} (h : l.length ≤ n) :
    (l ++ l').getD n d = l'.getD (n - l.length) d := List.getD_append_right _ _ _ _ h

theorem getElem_fins {n : ℕ} (i : ℕ) (h : i < (fins n).length) : (fins n)[i] = ⟨i, by simpa using h⟩ := by
  simp [fins]

/-- The gadget columns at `c.1 K + c.2`. -/
theorem getD_cols {α : Type*} (K : ℕ) (v : Col K → α) (d : α) (c : Col K) :
    ((cols K).map v).getD (c.1 * K + c.2) d = v c := by
  rw [cols, List.map_flatMap, getD_flatMap_unif _ _ K (fun _ => by simp) d (by simp; omega) c.2.isLt]
  rw [getD_map_lt _ _ _ (by simp)]
  simp [fins]


theorem length_flatMap_const {α β : Type*} (l : List α) (g : α → List β) (L : ℕ)
    (hL : ∀ x, (g x).length = L) : (l.flatMap g).length = l.length * L := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, hL, ih]; ring

variable (D : Dims)

theorem length_bcols : (bcols D).length = D.mb + D.K := length_bcolsOf _ _

theorem len_mapB {α : Type*} (f : BCol (Wb D) (setting D).τ → α) : ((bcols D).map f).length = D.mb + D.K := by
  rw [List.length_map]; exact length_bcols D

theorem mpkF_B0 {κ : ℕ} (m : MPKt D κ) (w : Fin D.mb) : mpkF D m w = m.B 0 (Sum.inl w) := by
  unfold mpkF lget mpkList
  simp only [List.append_assoc]
  rw [getD_append_lt _ _ _ (by rw [length_flatMap_const (fins 2) (fun a => (bcols D).map (m.B a)) (D.mb + D.K) (fun _ => len_mapB D _)]; simp; omega)]
  rw [show (w : ℕ) = 0 * (D.mb + D.K) + w by simp,
    getD_flatMap_unif (fins 2) (fun a => (bcols D).map (m.B a)) (D.mb + D.K) (fun _ => len_mapB D _) _ (by simp) (by omega)]
  rw [getD_map_lt _ _ _ (by rw [length_bcols]; omega)]
  simp only [getElem_fins, bcols, bcolsOf]
  rw [List.getElem_append_left (by simp)]
  simp [fins]

theorem getElem_jhs (k : Jh D) (h : (k.1 : ℕ) * 2 + k.2 < (jhs D).length) :
    (jhs D)[(k.1 : ℕ) * 2 + k.2] = k := by
  have hk1 := k.1.isLt; have hk2 := k.2.isLt
  rw [← List.getD_eq_getElem _ k h, jhs,
    getD_flatMap_unif (fins D.b) (fun t => (fins 2).map fun s => (t, s)) 2 (fun _ => by simp) k
      (by simp <;> omega) hk2, getD_map_lt _ _ _ (by simp <;> omega)]
  simp [fins]

/-- Row `0` of a matrix at `c.1 K + c.2`. -/
theorem getD_matL_row0 (A : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (c : Col (setting D).τ) :
    (matL A).getD (c.1 * D.K + c.2) 0 = A 0 c := by
  have hc1 := c.1.isLt; have hc2 := c.2.isLt
  simp only [setting_τ] at hc2
  rw [matL, show (c.1 : ℕ) * D.K + c.2 = 0 * (2 * D.K) + (c.1 * D.K + c.2) by ring,
    getD_flatMap_unif (fins 2) (fun a => rowL (A a)) (2 * D.K) (fun _ => length_rowL _) _ (by simp)
      (by nlinarith)]
  exact getD_cols (setting D).τ (A (fins 2)[0]) 0 c |>.trans (by simp [fins])

theorem matF_row0 (A : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (c : Col (setting D).τ) :
    matF D A (c.1 * D.K + c.2) = A 0 c := getD_matL_row0 D A c

theorem mpkF_H {κ : ℕ} (m : MPKt D κ) (k : Jh D) (c : Col (setting D).τ) :
    mpkF D m (2 * (D.mb + D.K) + (k.1 * 2 + k.2) * (4 * D.K) + (c.1 * D.K + c.2)) = m.H k 0 c := by
  unfold mpkF lget mpkList
  simp only [List.append_assoc]
  have hk1 := k.1.isLt; have hk2 := k.2.isLt; have hc1 := c.1.isLt; have hc2 := c.2.isLt
  simp only [setting_τ] at hc2
  have hl1 := length_flatMap_const (fins 2) (fun a => (bcols D).map (m.B a)) (D.mb + D.K) (fun _ => len_mapB D _)
  have hl2 := length_flatMap_const (jhs D) (fun k => matL (m.H k)) (4 * D.K) (fun _ => length_matL _)
  simp only [List.length_finRange, length_jhs] at hl1 hl2
  rw [getD_append_ge _ _ _ (by rw [hl1]; omega), hl1,
    show 2 * (D.mb + D.K) + (k.1 * 2 + k.2) * (4 * D.K) + (c.1 * D.K + c.2) - 2 * (D.mb + D.K) =
      (k.1 * 2 + k.2) * (4 * D.K) + (c.1 * D.K + c.2) by omega]
  rw [getD_append_lt _ _ _ (by rw [hl2]; nlinarith)]
  rw [getD_flatMap_unif (jhs D) (fun k => matL (m.H k)) (4 * D.K) (fun _ => length_matL _) _
    (by rw [length_jhs]; omega) (by nlinarith), getElem_jhs]
  exact getD_matL_row0 D _ c


theorem mpkF_d {κ : ℕ} (m : MPKt D κ) : mpkF D m (nMPK D κ - 2) = m.d 0 := by
  have key : ∀ (X : List (Rg D)) (a b' : Rg D), (X ++ [a, b']).length = nMPK D κ →
      (X ++ [a, b']).getD (nMPK D κ - 2) 0 = a := by
    intro X a b' h
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    rw [List.getD_append_right _ _ _ _ (by omega), show nMPK D κ - 2 - X.length = 0 by omega]
    rfl
  have h := length_mpkList m
  unfold mpkF lget
  unfold mpkList at h ⊢
  exact key _ _ _ h

/-! ### The key -/

theorem length_keyA (k : Keyt D) :
    ((fins (2 ^ D.b)).flatMap (fun i => (bcolsOf D.mb D.K).map fun c => k (.inl (i, c)))).length =
      2 ^ D.b * (D.mb + D.K) := by
  rw [length_flatMap_const _ _ (D.mb + D.K) (fun _ => by simp)]; simp

theorem length_keyE (k : Keyt D) :
    ((fins (2 ^ D.b)).flatMap (fun i => (jhs D).flatMap fun j =>
      (cols D.K).map fun c => k (.inr (.inl (i, j, c))))).length = 2 ^ D.b * (2 * D.b * (2 * D.K)) := by
  rw [length_flatMap_const _ _ (2 * D.b * (2 * D.K)) (fun _ => by
    rw [length_flatMap_const _ _ (2 * D.K) (fun _ => by simp)]; simp)]; simp

theorem keyF_tail' (k : Keyt D) (q : ℕ) :
    keyF D k (2 ^ D.b * (D.mb + D.K) + q) =
      ((fins (2 ^ D.b)).flatMap (fun i => (jhs D).flatMap fun j =>
        (cols D.K).map fun c => k (.inr (.inl (i, j, c)))) ++
        (cols D.K).map fun c => k (.inr (.inr c))).getD q 0 := by
  unfold keyF lget keyList
  rw [List.append_assoc, getD_append_ge _ _ _ (by rw [length_keyA]; omega), length_keyA,
    Nat.add_sub_cancel_left]

theorem keyF_short (k : Keyt D) (i : Fin (2 ^ D.b)) (w : Fin D.mb) :
    keyF D k (i * (D.mb + D.K) + w) = k (.inl (i, .inl w)) := by
  have hi := i.isLt; have hw := w.isLt
  unfold keyF lget keyList
  rw [List.append_assoc, getD_append_lt _ _ _ (by rw [length_keyA]; nlinarith),
    getD_flatMap_unif _ _ (D.mb + D.K) (fun _ => by simp) _ (by simp) (by omega),
    getD_map_lt _ _ _ (by simp; omega)]
  simp only [bcolsOf]
  rw [List.getElem_append_left (by simp)]
  simp [fins]

theorem keyF_eta (k : Keyt D) (i : Fin (2 ^ D.b)) (j : Jh D) (c : Col D.K) :
    keyF D k (2 ^ D.b * (D.mb + D.K) + ((i * (2 * D.b) + ((j.1 : ℕ) * 2 + j.2)) * (2 * D.K) +
      (c.1 * D.K + c.2))) = k (.inr (.inl (i, j, c))) := by
  have hi := i.isLt; have hj1 := j.1.isLt; have hj2 := j.2.isLt
  have hc1 := c.1.isLt; have hc2 := c.2.isLt
  have hjj : (j.1 : ℕ) * 2 + j.2 < 2 * D.b := by omega
  have hcc : (c.1 : ℕ) * D.K + c.2 < 2 * D.K := by
    have : (c.1 : ℕ) ≤ 1 := by omega
    nlinarith
  have h1 : ((j.1 : ℕ) * 2 + j.2) * (2 * D.K) + (c.1 * D.K + c.2) < 2 * D.b * (2 * D.K) := by
    have : ((j.1 : ℕ) * 2 + j.2 + 1) * (2 * D.K) ≤ 2 * D.b * (2 * D.K) := Nat.mul_le_mul_right _ hjj
    nlinarith
  have h2 : (i : ℕ) * (2 * D.b * (2 * D.K)) + (((j.1 : ℕ) * 2 + j.2) * (2 * D.K) + (c.1 * D.K + c.2)) <
      2 ^ D.b * (2 * D.b * (2 * D.K)) := by
    have : ((i : ℕ) + 1) * (2 * D.b * (2 * D.K)) ≤ 2 ^ D.b * (2 * D.b * (2 * D.K)) :=
      Nat.mul_le_mul_right _ hi
    nlinarith
  rw [keyF_tail',
    show (i * (2 * D.b) + ((j.1 : ℕ) * 2 + j.2)) * (2 * D.K) + (c.1 * D.K + c.2) =
      i * (2 * D.b * (2 * D.K)) + (((j.1 : ℕ) * 2 + j.2) * (2 * D.K) + (c.1 * D.K + c.2)) by ring,
    getD_append_lt _ _ _ (by rw [length_keyE]; exact h2),
    getD_flatMap_unif _ _ (2 * D.b * (2 * D.K)) (fun _ => by
      rw [length_flatMap_const _ _ (2 * D.K) (fun _ => by simp)]; simp) _ (by simp) h1,
    getD_flatMap_unif _ _ (2 * D.K) (fun _ => by simp) _ (by rw [length_jhs]; exact hjj) hcc,
    getElem_jhs, getD_cols]
  simp [fins]

theorem keyF_L (k : Keyt D) (c : Col D.K) :
    keyF D k (2 ^ D.b * (D.mb + D.K) + (2 ^ D.b * (2 * D.b * (2 * D.K)) + (c.1 * D.K + c.2))) =
      k (.inr (.inr c)) := by
  rw [keyF_tail', getD_append_ge _ _ _ (by rw [length_keyE]; omega), length_keyE,
    Nat.add_sub_cancel_left, getD_cols]

/-! ### Sums over pairs -/

theorem sum_pair {R : Type*} [AddCommMonoid R] (n L : ℕ) (f : ℕ → R) :
    ∑ x : Fin n × Fin L, f (x.1 * L + x.2) = ∑ q ∈ Finset.range (n * L), f q := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun x => ?_
  rw [finProdFinEquiv_apply_val]; congr 1; ring

end AdvancedCryptography.ExpLUT.Arch.KGC1
