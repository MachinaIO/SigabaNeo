import PE.ExpLUT.RunKeyGenC2Loop

/-!
# The tests and the output of `keyMidC2`, over abstract dimensions

* `boxOK_iff`: the tests of the blocks `β_i` and of the last columns hold exactly when the short
  part of the key is in the small box;
* `hasR_mask`: the masked key is the key of the outcome of box rejection;
* `words_eq`: the two unpacked words are the secret key word.

The statements are over abstract dimensions `D`, so that ring elements of `Rg D` and of
`RR D.N D.K` are compared without evaluating concrete dimensions.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGC2

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim AdvancedCryptography.ExpLUT.Arch

/-- The `n` ring elements of `f` from `o` have all coefficients within `R` (the test `InBox`). -/
def BoxOK {N K : ℕ} (R n o : ℕ) (f : ℕ → RR N K) : Prop :=
  ∀ r < n, ∀ j : Fin N, zabs ((f (o + r)).coeffs j) ≤ R

theorem toNat_decide_boxOK {N K : ℕ} (R n o : ℕ) (f : ℕ → RR N K) [Decidable (BoxOK R n o f)] :
    (decide (∀ r < n, ∀ j : Fin N, zabs ((f (o + r)).coeffs j) ≤ R)).toNat =
      if BoxOK R n o f then 1 else 0 := by
  by_cases h : BoxOK R n o f
  · rw [if_pos h]; simpa [BoxOK] using h
  · rw [if_neg h]; simpa [BoxOK] using h

section Generic

variable (D : Dims)

/-- **The tests of the key** hold exactly when the short part is in the small box. -/
theorem boxOK_iff (x : Samplers.PI D → Rg D) (z : Samplers.ZI D → Rg D) (R : ℕ) :
    (BoxOK (N := D.N) (K := D.K) R (2 ^ D.b * (2 * D.b) * (2 * D.K) + 2 * D.K)
        (2 ^ D.b * (D.mb + D.K)) (keyF D (assemble x z)) ∧
      ∀ i < 2 ^ D.b, BoxOK (N := D.N) (K := D.K) R D.mb (i * (D.mb + D.K)) (keyF D (assemble x z))) ↔
      (∀ i w, CoefOK D R (x (.inl (i, w)))) ∧ ∀ q, CoefOK D R (x (.inr q)) := by
  have hE : BoxOK (N := D.N) (K := D.K) R (2 ^ D.b * (2 * D.b) * (2 * D.K) + 2 * D.K)
      (2 ^ D.b * (D.mb + D.K)) (keyF D (assemble x z)) ↔ ∀ q, CoefOK D R (x (.inr q)) :=
    tail_all_iff D (assemble x z) (CoefOK D R)
  have hT : (∀ i < 2 ^ D.b, BoxOK (N := D.N) (K := D.K) R D.mb (i * (D.mb + D.K))
      (keyF D (assemble x z))) ↔ ∀ i w, CoefOK D R (x (.inl (i, w))) := by
    constructor
    · intro h i w
      have := h i.1 i.2 w.1 w.2
      have e : keyF D (assemble x z) (i.1 * (D.mb + D.K) + w.1) =
          assemble x z (.inl (⟨i.1, i.2⟩, .inl ⟨w.1, w.2⟩)) := keyF_short D _ i.2 w.2
      rw [e] at this
      exact this
    · intro h i hi r hr
      show CoefOK D R _
      have e : keyF D (assemble x z) (i * (D.mb + D.K) + r) =
          assemble x z (.inl (⟨i, hi⟩, .inl ⟨r, hr⟩)) := keyF_short D _ hi hr
      rw [e]
      exact h _ _
  rw [hE, hT, and_comm]

/-- **The masked key** is the key of the outcome `o` of box rejection. -/
theorem hasR_mask (x : Samplers.PI D → Rg D) (z : Samplers.ZI D → Rg D) (Q : Prop) [Decidable Q]
    (A : Finset (Samplers.PI D → Rg D)) (hQ : Q ↔ x ∈ A)
    (o : Option ((Samplers.PI D → Rg D) × (Samplers.ZI D → Rg D)))
    (ho1 : x ∈ A → o = some (x, z)) (ho2 : x ∉ A → o = none) {s : Store} {b : String} {n : ℕ}
    (h : HasR D.N D.K s b n (fun r => if (if Q then 1 else 0) = 0 then 0 else keyF D (assemble x z) r)) :
    HasR D.N D.K s b n (keyF D (keyOfOutput o)) := by
  refine hasR_congr h fun r _ => ?_
  by_cases hx : x ∈ A
  · rw [if_pos (hQ.mpr hx), ho1 hx]; rfl
  · rw [if_neg (fun h => hx (hQ.mp h)), ho2 hx]
    exact (keyF_zero D r).symm

theorem hasR_gk_zero {k1 k0 : Keyt D} {s : Store} {b : String} {n : ℕ}
    (h : HasR D.N D.K s b n (keyF D k0)) : HasR D.N D.K s b n (Gk D k1 k0 0) :=
  hasR_congr h fun r _ => (gk_zero D k1 k0 r).symm

theorem hasR_gk_last (T : Matrix (Wb D) (Fin (setting D).τ) (Rg D)) (z : Samplers.ZI D → Rg D)
    (p : Samplers.PI D → Rg D) {s : Store} {b : String} {n : ℕ}
    (h : HasR D.N D.K s b n (Gk D (assemble (p - realTrap T z) z) (assemble p 0) (2 ^ D.b))) :
    HasR D.N D.K s b n (keyF D (assemble (p - realTrap T z) z)) :=
  hasR_congr h fun r _ => gk_last D T z p r

theorem unchunk_app (w : ℕ) (a b : List ℕ) : unchunk w (a ++ b) = unchunk w a ++ unchunk w b :=
  List.flatMap_append

/-- **The two unpacked words** are the secret key word. -/
theorem words_eq {κ : ℕ} (m : MPKt D κ) (k : Keyt D) :
    unchunk D.K (rlist D.N D.K (nMPK D κ) (mpkF D m)) ++
        unchunk D.K (rlist D.N D.K (nKey D) (keyF D k)) = skWord D m k := by
  rw [skWord, ringsWord, List.flatMap_append, unchunk_app, mpkF, keyF,
    rlist_lget D _ (length_mpkList m), rlist_lget D _ (length_keyList k)]

theorem bitsToNats_append (a b : List Bool) : bitsToNats a ++ bitsToNats b = bitsToNats (a ++ b) :=
  (List.map_append ..).symm

end Generic

/-- Two writes filling an array. -/
theorem wr_two (a : Array ℕ) (Y1 Y2 : List ℕ) (h : a.size = Y1.length + Y2.length) :
    wr (wr a 0 Y1) Y1.length Y2 = (Y1 ++ Y2).toArray := by
  have e1 : wr a 0 Y1 = (Y1 ++ a.toList.drop Y1.length ++ []).toArray := by
    simp [wr]
  rw [e1, wr_mid _ _ _ _ _ rfl (by simp [h]), List.append_nil]

end AdvancedCryptography.ExpLUT.Arch.KGC2
