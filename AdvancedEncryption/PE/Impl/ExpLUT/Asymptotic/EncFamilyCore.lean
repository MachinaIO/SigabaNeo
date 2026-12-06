import PE.Impl.ExpLUT.Prog.EncTightCore

/-! Composition of the four disjoint encryption phases for any family dimensions. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.EncW AdvancedEncryption.ExpLUT.Prog.EncTight
set_option maxRecDepth 100000

theorem core_from_phases (D : Dims) (ρ : List ℕ) {sr sh sa st orow oh oa ot : Asg}
    {R H A T : ℕ} (row : TB mrowP ρ sr orow R) (helper : TB (helperPairsP D 0 D.b) ρ sh oh H)
    (aut : TB (autBlocksP D 0 D.b) ρ sa oa A) (tail : TB tailP ρ st ot T)
    (h0 : bnd ρ sh (0 : Fin 69) = top ρ) (a0 : bnd ρ sa (0 : Fin 85) = top ρ)
    (t0 : bnd ρ st (0 : Fin 104) = top ρ)
    (ℓ : Fin 326 → ℕ) (hM : ∀ t, ℓ t ≤ top ρ)
    (hb : ∀ j, ℓ (coreTape (bSlot j)) ≤ bnd ρ sr j)
    (hh : ∀ j, ℓ (coreTape (helperSlot j)) ≤ bnd ρ sh j)
    (ha : ∀ j, ℓ (coreTape (autSlot j)) ≤ bnd ρ sa j)
    (ht : ∀ j, ℓ (coreTape (tailSlot j)) ≤ bnd ρ st j) :
    timeBoundT (map coreTape (encCoreP D)) ℓ ≤ R + (H + (A + T)) ∧
      ∀ t, lenBoundT (map coreTape (encCoreP D)) ℓ t ≤ top ρ := by
  have e : map coreTape (encCoreP D) =
      .seq (map (coreTape ∘ bSlot) mrowP)
        (.seq (map (coreTape ∘ helperSlot) (helperPairsP D 0 D.b))
          (.seq (map (coreTape ∘ autSlot) (autBlocksP D 0 D.b))
            (map (coreTape ∘ tailSlot) tailP))) := by
    simp only [encCoreP, map_seq_enc, map_map_enc]
  rw [e]
  have hM' := hM
  obtain ⟨a1, b1, c1⟩ := row 326 _ (coreTape_inj.comp bSlot_inj) ℓ hb hM'
  set ℓ₁ := lenBoundT (map (coreTape ∘ bSlot) mrowP) ℓ with hℓ₁
  -- the later phases' nonzero tapes are untouched by the earlier ones
  have o1 : ∀ {off n} (hn : off + n < 321) (j : Fin (n + 1)), j ≠ 0 → 65 ≤ off →
      ℓ₁ (coreTape (phaseSlot off n hn j)) = ℓ (coreTape (phaseSlot off n hn j)) := by
    intro off n hn j hj hoff
    exact lenBoundT_map_off (coreTape ∘ bSlot) mrowP
      (fun i => core_sep (off := 0) (n := 65) (by decide) hn (by omega) i j hj) ℓ
  obtain ⟨a2, b2, c2⟩ := helper 326 _
    (coreTape_inj.comp helperSlot_inj) ℓ₁ (fun j => by
      by_cases hj : j = 0
      · subst hj; rw [h0]; exact b1 _
      · show ℓ₁ (coreTape (phaseSlot 65 68 _ j)) ≤ _
        rw [o1 _ j hj le_rfl]; exact hh j) b1
  set ℓ₂ := lenBoundT (map (coreTape ∘ helperSlot) (helperPairsP D 0 D.b)) ℓ₁ with hℓ₂
  have o2 : ∀ {off n} (hn : off + n < 321) (j : Fin (n + 1)), j ≠ 0 → 133 ≤ off →
      ℓ₂ (coreTape (phaseSlot off n hn j)) = ℓ (coreTape (phaseSlot off n hn j)) := by
    intro off n hn j hj hoff
    show lenBoundT (map (coreTape ∘ helperSlot) (helperPairsP D 0 D.b)) ℓ₁
      (coreTape (phaseSlot off n hn j)) = _
    rw [lenBoundT_map_off (coreTape ∘ helperSlot) (helperPairsP D 0 D.b)
      (fun i => core_sep (off := 65) (n := 68) (by decide) hn (by omega) i j hj) ℓ₁]
    exact o1 hn j hj (by omega)
  obtain ⟨a3, b3, c3⟩ := aut 326 _
    (coreTape_inj.comp autSlot_inj) ℓ₂ (fun j => by
      by_cases hj : j = 0
      · subst hj; rw [a0]; exact b2 _
      · show ℓ₂ (coreTape (phaseSlot 133 84 _ j)) ≤ _
        rw [o2 _ j hj le_rfl]; exact ha j) b2
  set ℓ₃ := lenBoundT (map (coreTape ∘ autSlot) (autBlocksP D 0 D.b)) ℓ₂ with hℓ₃
  obtain ⟨a4, b4, c4⟩ := tail 326 _ (coreTape_inj.comp tailSlot_inj) ℓ₃ (fun j => by
      by_cases hj : j = 0
      · subst hj; rw [t0]; exact b3 _
      · show lenBoundT (map (coreTape ∘ autSlot) (autBlocksP D 0 D.b)) ℓ₂
          (coreTape (phaseSlot 217 103 (by decide) j)) ≤ _
        rw [lenBoundT_map_off (t := coreTape (phaseSlot 217 103 (by decide) j))
          (coreTape ∘ autSlot) (autBlocksP D 0 D.b)
          (fun i => core_sep (off := 133) (n := 84) (off' := 217) (n' := 103) (by decide) (by decide)
            (by omega) i j hj) ℓ₂,
          o2 _ j hj (by omega)]
        exact ht j) b3
  refine ⟨?_, fun t => ?_⟩
  swap
  · rw [lenBoundT_seq_enc, lenBoundT_seq_enc, lenBoundT_seq_enc, ← hℓ₁, ← hℓ₂, ← hℓ₃]
    exact b4 t
  rw [timeBoundT_seq, ← hℓ₁, timeBoundT_seq, ← hℓ₂, timeBoundT_seq, ← hℓ₃]
  exact Nat.add_le_add c1 (Nat.add_le_add c2 (Nat.add_le_add c3 c4))

end AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
