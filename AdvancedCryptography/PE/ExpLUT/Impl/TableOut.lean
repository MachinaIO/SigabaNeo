import PE.ExpLUT.Impl.TableRun

/-!
# The outputs at the end of the main phase (`TableParse` machine)

The verdict is `okB` (`g2_mEnd`), the table the entries cut to `b` bits (`tab_mEnd`), the modes
`0^t 1` (`mode_mEnd`).
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTWords SigabaNeo.ComponentMachines.ExpLUTTable
open scoped Prog
open TableSpec

namespace TableTM

section
variable (S b T M Wl : ℕ) (W : List Bool) (l : ℕ)

theorem mode_mEnd : (mEnd S b T M Wl W l).mode = List.replicate (T - 1) false ++ [true] := by
  simp [mEnd, finS, c0, carryOp_zeroOp_snd]

theorem emitted_entV (t i : ℕ) (hi : i < t) :
    emitted S b (entV S W l i) =
      (List.range (2 ^ b)).flatMap (fun u => Component.bitsBE b (entry S b t (W.take l) i u)) := by
  simp only [emitted, entV, entry, if_pos hi]

theorem emitted_outV (t : ℕ) :
    emitted S b (outV W l (aw S * (2 ^ aw S * t))) =
      (List.range (2 ^ b)).flatMap (fun u => Component.bitsBE b (entry S b t (W.take l) t u)) := by
  simp only [emitted, outV, entry, lt_irrefl, if_false]
  congr 1; funext u; congr 3; ring

theorem tab_mEnd (hT : 1 ≤ T) : (mEnd S b T M Wl W l).tab =
    (List.range T).flatMap (fun i =>
      (List.range (2 ^ b)).flatMap (fun u => Component.bitsBE b (entry S b (T - 1) (W.take l) i u))) := by
  obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hZ := length_flatMap_range (fun i' => emitted S b (entV S W l i')) _
    (fun _ => length_emitted S b _) t
  have h0 : (m0 S b (t + 1) Wl W l).tab.length = (t + 1) * (2 ^ b * b) := by
    simp [m0]; ring
  simp only [mEnd, finS, atP, outOut, lay_tab, Nat.add_sub_cancel]
  rw [drop_push _ _ _ _ _ (by simp only [List.length_append, hZ, h0]; nlinarith),
    show t * (2 ^ b * b) + 2 ^ b * b = (t + 1) * (2 ^ b * b) by ring, ← h0, List.drop_left,
    flatMap_range_succ, emitted_outV]
  congr 1
  refine List.flatMap_congr (fun i hi => ?_)
  exact emitted_entV S b W l t i (List.mem_range.mp hi)

theorem entW_eq_iff (hS : 0 < S) (i u p : ℕ) :
    entW S W l i u = Component.bitsBE (aw S + 1) (blkv (aw S) (W.take l) p) ↔
      ent S (aw S) (W.take l) (aw S * (2 ^ aw S * i + u)) = blkv (aw S) (W.take l) p := by
  have h1 : ent S (aw S) (W.take l) (aw S * (2 ^ aw S * i + u)) < S := Nat.mod_lt _ hS
  have h2 := blkv_lt (aw S) (W.take l) p
  have h3 : S ≤ 2 ^ aw S := by have := le_pow_tableAddress S; unfold aw; omega
  have h4 : 2 ^ aw S < 2 ^ (aw S + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact bitsBE_inj (by omega) (by omega)

theorem outW_eq_iff (p0 u : ℕ) (x : Bool) :
    outW S W l p0 u = Component.bitsBE (aw S + 1) x.toNat ↔ TableSpec.rd (W.take l) (p0 + u) = x := by
  have h4 : 2 ≤ 2 ^ (aw S + 1) := Nat.le_self_pow (by omega) 2
  rw [outW, bitsBE_inj (by have := Bool.toNat_le (TableSpec.rd (W.take l) (p0 + u)); omega)
    (by have := Bool.toNat_le x; omega)]
  cases TableSpec.rd (W.take l) (p0 + u) <;> cases x <;> simp

theorem badL_iff (hS : 0 < S) (t : ℕ) :
    (List.range t).any (fun i => canFail S W l i || padFail S W l i) = true ↔
      ¬ ((∀ i < t, ∀ v < 256 * S, blkv (aw S) (W.take l) (aw S * (2 ^ aw S * i + v)) < S) ∧
        (∀ i < t, ∀ v < 2 ^ aw S, 256 * S ≤ v →
          blkv (aw S) (W.take l) (aw S * (2 ^ aw S * i + v)) =
            ent S (aw S) (W.take l) (aw S * (2 ^ aw S * i + (v - 256 * S))))) := by
  simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true, canFail, padFail,
    Bool.not_eq_true', decide_eq_false_iff_not, entW_eq_iff S W l hS]
  constructor
  · rintro ⟨i, hi, h | h⟩ ⟨hc, hp⟩
    · obtain ⟨u, hu, h⟩ := h
      exact h (hc i hi u hu)
    · obtain ⟨u, hu, h⟩ := h
      have := hp i hi (256 * S + u) (by omega) (by omega)
      rw [Nat.add_sub_cancel_left, ← Nat.add_assoc] at this
      exact h this.symm
  · intro h
    by_contra hn
    push_neg at hn
    apply h
    constructor
    · intro i hi v hv
      have := (hn i hi).1 v hv
      simpa using this
    · intro i hi v hv hCv
      have := (hn i hi).2 (v - 256 * S) (by omega)
      rw [show 2 ^ aw S * i + 256 * S + (v - 256 * S) = 2 ^ aw S * i + v by omega] at this
      exact this.symm

theorem opFail_iff (t : ℕ) :
    opFail S W l (aw S * (2 ^ aw S * t)) = true ↔
      ¬ (∀ v < 2 ^ aw S, 256 * S ≤ v → TableSpec.rd (W.take l) (t * 2 ^ aw S * aw S + v) =
        TableSpec.rd (W.take l) (t * 2 ^ aw S * aw S + (v - 256 * S))) := by
  have e : aw S * (2 ^ aw S * t) = t * 2 ^ aw S * aw S := by ring
  simp only [opFail, List.any_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not,
    outW_eq_iff, e]
  constructor
  · rintro ⟨u, hu, h⟩ hp
    have := hp (256 * S + u) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left, ← Nat.add_assoc] at this
    exact h this.symm
  · intro h
    by_contra hn
    push_neg at hn
    apply h
    intro v hv hCv
    have := hn (v - 256 * S) (by omega)
    rw [show t * 2 ^ aw S * aw S + 256 * S + (v - 256 * S) = t * 2 ^ aw S * aw S + v by omega]
      at this
    exact this.symm

theorem g2_mEnd (hS : 0 < S) (hl : l < 2 ^ Wl) (hT : 1 ≤ T) :
    (mEnd S b T M Wl W l).g2 = [okB S (T - 1) (W.take l)] := by
  obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  have hN : aw S * (2 ^ aw S * t) + 2 ^ aw S = t * 2 ^ aw S * aw S + 2 ^ aw S := by ring
  simp only [mEnd, finS, atP, outOut, c0, Nat.add_sub_cancel, ge_lcAt Wl l _ hl, lay_bad, hN]
  congr 1
  have hm0 : (m0 S b (t + 1) Wl W l).bad = false := rfl
  rw [hm0, Bool.false_or, Bool.eq_iff_iff]
  simp only [okB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    Bool.or_eq_false_iff, Bool.eq_false_iff, ne_eq, badL_iff S W l hS, opFail_iff S W l,
    imp_false, not_or, not_not, List.drop_eq_nil_iff, List.length_take, decide_eq_false_iff_not,
    not_lt]
  rw [← hN]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨⟨by omega, h2.1⟩, h2.2⟩, h3⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨⟨by omega, ⟨h2, h3⟩, h4⟩, by omega⟩

end

end TableTM

end AdvancedCryptography.ExpLUT.Arch
