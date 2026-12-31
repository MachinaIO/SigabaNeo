import PE.ExpLUT.RunKeyGenDefs

/-!
# Lemmas for the end of the computation of `keyGen`

The entries of the key word (`keyF_short`, `keyF_gad`, `keyF_tail_congr`), of the trapdoor
(`trF_eq`) and of the gadget coordinates (`zF_eq`); the meanings of `Mask`, `Unpack` and `Frame` on
lists of ring elements.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGC2

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim AdvancedCryptography.ExpLUT.Arch

/-! ### Lists -/

theorem getD_flatMap_block {α β : Type*} (g : α → List β) (L : ℕ) (d : β) :
    ∀ (l : List α), (∀ a ∈ l, (g a).length = L) → ∀ (i j : ℕ) (hi : i < l.length), j < L →
      (l.flatMap g).getD (i * L + j) d = (g l[i]).getD j d
  | [], _, i, _, hi, _ => by simp at hi
  | a :: l, hL, i, j, hi, hj => by
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getD_append _ _ _ _ (by rw [hL a (.head _)]; exact hj)]
    | succ i =>
      rw [show (i + 1) * L + j = (g a).length + (i * L + j) by rw [hL a (.head _)]; ring,
        List.getD_append_right _ _ _ _ (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ]
      exact getD_flatMap_block g L d l (fun b hb => hL b (.tail _ hb)) i j
        (by simp at hi; omega) hj

theorem getD_eq_zero_of_all {D : Dims} (l : List (Rg D)) (h : ∀ y ∈ l, y = 0) (r : ℕ) :
    l.getD r 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases hr : l[r]? with
  | none => rfl
  | some y => exact h y (List.mem_of_getElem? hr)

theorem map_range_getD {α : Type*} (l : List α) (d : α) :
    (List.range l.length).map (fun r => l.getD r d) = l := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]

variable (D : Dims)

/-! ### The key word -/

/-- The short coordinates of the blocks `β_i`. -/
abbrev keyA (k : Keyt D) : List (Rg D) :=
  (fins (2 ^ D.b)).flatMap (fun i => (bcolsOf D.mb D.K).map fun c => k (.inl (i, c)))

/-- The blocks `η_{i,k}` and the last columns. -/
abbrev keyT (k : Keyt D) : List (Rg D) :=
  (fins (2 ^ D.b)).flatMap (fun i => (jhs D).flatMap fun j =>
      (cols D.K).map fun c => k (.inr (.inl (i, j, c)))) ++
    (cols D.K).map fun c => k (.inr (.inr c))

theorem keyList_eq (k : Keyt D) : keyList k = keyA D k ++ keyT D k := by
  simp only [keyList, List.append_assoc]

theorem length_keyA (k : Keyt D) : (keyA D k).length = 2 ^ D.b * (D.mb + D.K) := by
  simp [keyA, List.length_flatMap]

theorem length_keyT (k : Keyt D) :
    (keyT D k).length = 2 ^ D.b * (2 * D.b) * (2 * D.K) + 2 * D.K := by
  have h1 := length_keyList k
  rw [keyList_eq, List.length_append, length_keyA] at h1
  simp only [nKey] at h1
  omega

theorem keyF_short (k : Keyt D) {i w : ℕ} (hi : i < 2 ^ D.b) (hw : w < D.mb) :
    keyF D k (i * (D.mb + D.K) + w) = k (.inl (⟨i, hi⟩, .inl ⟨w, hw⟩)) := by
  unfold keyF lget
  rw [keyList_eq, List.getD_append _ _ _ _ (by rw [length_keyA]; nlinarith),
    getD_flatMap_block _ (D.mb + D.K) 0 _ (fun a _ => by simp) i w (by simpa using hi) (by omega)]
  simp only [List.getElem_finRange, bcolsOf]
  rw [List.map_append, List.getD_append _ _ _ _ (by simpa using hw)]
  simp [List.getD_eq_getElem?_getD, hw]

theorem keyF_gad (k : Keyt D) {i c : ℕ} (hi : i < 2 ^ D.b) (hc : c < D.K) :
    keyF D k (i * (D.mb + D.K) + D.mb + c) = k (.inl (⟨i, hi⟩, .inr ⟨c, hc⟩)) := by
  unfold keyF lget
  rw [keyList_eq, List.getD_append _ _ _ _ (by rw [length_keyA]; nlinarith), Nat.add_assoc,
    getD_flatMap_block _ (D.mb + D.K) 0 _ (fun a _ => by simp) i (D.mb + c) (by simpa using hi)
      (by omega)]
  simp only [List.getElem_finRange, bcolsOf]
  rw [List.map_append, List.getD_append_right _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD, hc]

theorem keyF_tail (k : Keyt D) (q : ℕ) :
    keyF D k (2 ^ D.b * (D.mb + D.K) + q) = (keyT D k).getD q 0 := by
  unfold keyF lget
  rw [keyList_eq, ← length_keyA D k, List.getD_append_right _ _ _ _ (by omega),
    Nat.add_sub_cancel_left]

theorem keyF_tail_congr (k1 k2 : Keyt D) (h : ∀ q, k1 (.inr q) = k2 (.inr q)) (q : ℕ) :
    keyF D k1 (2 ^ D.b * (D.mb + D.K) + q) = keyF D k2 (2 ^ D.b * (D.mb + D.K) + q) := by
  rw [keyF_tail, keyF_tail]
  simp only [keyT, h]

theorem keyF_zero (r : ℕ) : keyF D 0 r = 0 :=
  getD_eq_zero_of_all _ (fun y hy => by
    simp only [keyList, List.mem_append, List.mem_flatMap, List.mem_map, Pi.zero_apply] at hy
    rcases hy with (⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl) r

theorem rlist_lget (l : List (Rg D)) {n : ℕ} (hn : l.length = n) :
    rlist D.N D.K n (lget D l) = l.flatMap (coefsOf D) := by
  rw [rlist_eq, ← hn]
  unfold lget
  rw [map_range_getD]

/-! ### The trapdoor and the gadget coordinates -/

theorem trF_eq (T : Matrix (Wb D) (Fin (setting D).τ) (Rg D)) {w c : ℕ} (hw : w < D.mb)
    (hc : c < D.K) : trF D T (w * D.K + c) = T ⟨w, hw⟩ ⟨c, hc⟩ := by
  unfold trF lget trList
  rw [getD_flatMap_block _ D.K 0 _ (fun a _ => by simp) w c (by simpa using hw) hc]
  simp [List.getD_eq_getElem?_getD, hc]

theorem zF_eq (z : Samplers.ZI D → Rg D) {i c : ℕ} (hi : i < 2 ^ D.b) (hc : c < D.K) :
    zF D z (i * D.K + c) = z (⟨i, hi⟩, ⟨c, hc⟩) := by
  have hK := D.K_pos
  have hlt : i * D.K + c < 2 ^ D.b * D.K := by nlinarith
  unfold zF
  rw [dif_pos hlt]
  congr 2
  · apply Fin.ext
    show (i * D.K + c) / D.K = i
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hc, Nat.zero_add]
  · apply Fin.ext
    show (i * D.K + c) % D.K = c
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

/-! ### Automorphisms -/

theorem σ_idx_eq (i : ℕ) (a : Rg D) :
    (setting D).E.σ ((setting D).idx i) a = sigmaE D.N D.K (2 ^ D.b) i a := by
  show autσ D.N (gGen D.N (2 ^ D.b) ^ i) a = aut D.N (gGen D.N (2 ^ D.b) ^ i) a
  exact autσ_of_odd ((setting D).idx_odd i) a

/-! ### Meanings -/

section Meanings

variable {N K : ℕ} (cs : List Bool)

theorem rcoefs_mod (a : RR N K) : (rcoefs N K a).map (· % 2 ^ K) = rcoefs N K a := by
  simp [rcoefs, List.map_ofFn, Function.comp_def]

theorem rlist_mod (n : ℕ) (f : ℕ → RR N K) : (rlist N K n f).map (· % 2 ^ K) = rlist N K n f := by
  simp only [rlist, List.map_flatMap, rcoefs_mod]

theorem meaning_Mask (n v : ℕ) (f : ℕ → RR N K) :
    Mask.meaning [n * N, K] [[v], rlist N K n f] cs =
      [rlist N K n fun r => if v = 0 then 0 else f r] := by
  rw [show Mask.meaning [n * N, K] [[v], rlist N K n f] cs =
    [if v = 0 then zeros (n * N) else (fit (n * N) (rlist N K n f)).map (· % 2 ^ K)] from rfl]
  by_cases hv : v = 0
  · simp only [hv, if_true]
    rw [show (fun _ : ℕ => (0 : RR N K)) = (0 : ℕ → RR N K) from rfl, rlist_zero_eq]; rfl
  · simp only [hv, if_false, fit_of_length (length_rlist_sf N K n f), rlist_mod]

theorem meaning_Unpack (n : ℕ) (xs : List ℕ) (h : xs.length = n * N) :
    Unpack.meaning [n * N, K] [xs] cs = [bitsToNats (unchunk K xs)] := by
  rw [show Unpack.meaning [n * N, K] [xs] cs = [fit (n * N * K) (bitsToNats (unchunk K xs))] from rfl,
    fit_of_length (by simp [h])]

theorem meaning_Frame (n : ℕ) (w : List Bool) (h : w.length = n) :
    Frame.meaning [n] [bitsToNats w] cs = [bitsToNats (frameBits w)] := by
  rw [show Frame.meaning [n] [bitsToNats w] cs = [bitsToNats (frameBits (natsToBits (fit n (bitsToNats w))))]
    from rfl, fit_of_length (by simp [h]), natsToBits_bitsToNats]

end Meanings

end AdvancedCryptography.ExpLUT.Arch.KGC2
