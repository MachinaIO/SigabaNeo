import PE.ExpLUT.ReductionOracleSelChanFits

/-!
# The selection channel: decoding attributes

Every word of `8 κ` bits is the word of an attribute (`exists_encAttribute`), the bytes of the
word of an attribute are its symbols (`bytesOf_encAttribute`), and the decoding of a query word
(`decode_attr`): `some x` with `encAttribute κ x = w` when `w` has `8 κ` bits, `none` otherwise.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open AdvancedCryptography.PE.Game

open SigabaNeo.CoinBlocks (slice)

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit Cslib Arch Dim AdvancedCryptography.PE
open AdvancedCryptography.PE.BranchingProgram

theorem symbolBits_w8 (a : Symbol w8) : symbolBits w8 a = Component.bitsBE 8 a.val := by
  simp [symbolBits, Component.bitsBE, List.ofFn_succ, List.range_succ, w8]

theorem ofBits_symbolBits (a : Symbol w8) : ofBits (symbolBits w8 a) = a.val := by
  rw [symbolBits_w8]; exact ofBits_bitsBE_of_lt (w := 8) a.isLt

theorem blk_flatMap (l : List (List Bool)) (h : ∀ b ∈ l, b.length = 8) :
    ∀ (i : ℕ) (hi : i < l.length), slice (l.flatMap id) (8 * i) 8 = l[i] := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    intro i hi
    have ha : a.length = 8 := h a List.mem_cons_self
    rcases i with _ | i
    · simp only [slice, List.flatMap_cons, id, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    · simp only [slice, List.flatMap_cons, id, List.getElem_cons_succ] at ih ⊢
      rw [List.drop_append, List.drop_of_length_le (by rw [ha]; omega),
        List.nil_append, show 8 * (i + 1) - a.length = 8 * i by rw [ha]; omega]
      exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) i (by simp at hi; omega)

/-- The bytes of the word of an attribute are its symbols. -/
theorem bytesOf_encAttribute (κ : ℕ) (x : Growing.Attribute κ) :
    bytesOf κ (Growing.encAttribute κ x) = (List.ofFn x).map Fin.val := by
  have he : Growing.encAttribute κ x = ((List.ofFn x).map (symbolBits w8)).flatMap id := by
    change (List.ofFn x).flatMap (symbolBits w8) = _
    rw [List.flatMap_map]; rfl
  apply List.ext_getElem (by simp [bytesOf])
  intro i h1 h2
  simp only [bytesOf, List.length_map, List.length_range] at h1
  simp only [bytesOf, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [he, blk_flatMap _ (by simp [length_symbolBits, w8]) i (by simpa using h1)]
  simp [ofBits_symbolBits]

theorem flatMap_blk (k : ℕ) : ∀ (w : List Bool), w.length = 8 * k →
    ((List.ofFn fun i : Fin k => slice w (8 * i.val) 8).flatMap id) = w := by
  induction k with
  | zero => intro w h; simp at h; simp [h]
  | succ k ih =>
    intro w h
    rw [List.ofFn_succ, List.flatMap_cons]
    have e : ∀ i : Fin k, slice w (8 * (i.succ : Fin (k + 1)).val) 8 = slice (w.drop 8) (8 * i.val) 8 := by
      intro i
      simp only [slice, Fin.val_succ, List.drop_drop]
      congr 2
      ring
    simp only [e]
    rw [ih (w.drop 8) (by rw [List.length_drop, h]; omega)]
    simp [slice, List.take_append_drop]

/-- The attribute of a word of `8 κ` bits. -/
def attrOfWord (κ : ℕ) (w : List Bool) : Growing.Attribute κ :=
  fun i => ⟨ofBits (slice w (8 * i.val) 8), by
    have := ofBits_lt (slice w (8 * i.val) 8)
    have hl : (slice w (8 * i.val) 8).length ≤ 8 := by simp [slice]
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) hl)⟩

theorem encAttribute_attrOfWord (κ : ℕ) (w : List Bool) (h : w.length = 8 * κ) :
    Growing.encAttribute κ (attrOfWord κ w) = w := by
  change (List.ofFn (attrOfWord κ w)).flatMap (symbolBits w8) = w
  have hb : ∀ i : Fin κ, symbolBits w8 (attrOfWord κ w i) = slice w (8 * i.val) 8 := by
    intro i
    rw [symbolBits_w8]
    simp only [attrOfWord]
    have hl : (slice w (8 * i.val) 8).length = 8 := by
      simp only [slice, List.length_take, List.length_drop, h]
      have := i.isLt
      omega
    conv_rhs => rw [← bitsBE_ofBits (slice w (8 * i.val) 8), hl]
  conv_rhs => rw [← flatMap_blk κ w h]
  rw [show (List.ofFn fun i : Fin κ => slice w (8 * i.val) 8) =
      (List.ofFn (attrOfWord κ w)).map (symbolBits w8) by
    rw [List.map_ofFn]; congr 1; funext i; exact (hb i).symm]
  rw [List.flatMap_map]; rfl

/-- **The decoding of a query word**. -/
theorem decode_attr (κ : ℕ) (w : List Bool) :
    decode (Growing.encAttribute κ) w =
      if w.length = 8 * κ then some (attrOfWord κ w) else none := by
  split_ifs with h
  · have hex : ∃ a, Growing.encAttribute κ a = w := ⟨_, encAttribute_attrOfWord κ w h⟩
    simp only [decode, hex, dite_true, Option.some.injEq]
    apply (Growing.encAttribute κ).injective
    rw [Classical.choose_spec hex, encAttribute_attrOfWord κ w h]
  · have hex : ¬ ∃ a, Growing.encAttribute κ a = w := by
      rintro ⟨a, rfl⟩
      exact h (by rw [Growing.attribute_length])
    simp only [decode, hex, dite_false]

theorem bytesOf_word (κ : ℕ) (w : List Bool) (h : w.length = 8 * κ) :
    bytesOf κ w = (List.ofFn (attrOfWord κ w)).map Fin.val := by
  conv_lhs => rw [← encAttribute_attrOfWord κ w h]
  exact bytesOf_encAttribute κ _

theorem attr_bytes (κ : ℕ) (w : List Bool) (h : w.length = 8 * κ) :
    Predicate.attr (attrOfWord κ w) = fun t : Pos κ => (bytesOf κ w).getD t 0 := by
  funext t
  rw [bytesOf_word κ w h]
  simp [Predicate.attr, List.getD_eq_getElem?_getD, t.isLt]

theorem length_bytesOf (κ : ℕ) (w : List Bool) : (bytesOf κ w).length = κ := by simp [bytesOf]

theorem lt_bytesOf (κ : ℕ) (w : List Bool) : ∀ v ∈ bytesOf κ w, v < 2 ^ 8 := by
  intro v hv
  simp only [bytesOf, List.mem_map, List.mem_range] at hv
  obtain ⟨i, -, rfl⟩ := hv
  have := ofBits_lt (slice w (8 * i) 8)
  have hl : (slice w (8 * i) 8).length ≤ 8 := by simp [slice]
  exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) hl)

end AdvancedCryptography.ExpLUT.Red.Oracle

end
