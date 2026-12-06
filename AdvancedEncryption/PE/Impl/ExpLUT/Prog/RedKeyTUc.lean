import PE.Impl.ExpLUT.Prog.RedKeyTRows
import PE.Impl.ExpLUT.Prog.RedKeyTPub
/-!
# Module 9: the clock of the `u` routine `uC` (cap `M`, generic)

`uC = ringOneC ; bRowC ; 11 := 17 ; clr 12 ; clr 13 ; uRowsC ; … ; decRowsC ; 20 := rDq`.
The rows (`rktURowC`, `rktURowsC`) use F3's generic recomposition/automorphism/inner-product
certificates (counter cap `M`): `2^22` rows of `≈ 2^408` steps at `M = 2^150`, affordable.
The accumulators `rIa` are reset to the zero word before each use, so the appended words are
single ring words.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace AdvancedEncryption.ExpLUT.Prog.RedKeyT

open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.MVM Cslib
open AdvancedEncryption.ExpLUT.Prog
open AdvancedEncryption.ExpLUT.Prog.KeyTime

/-! ### The standard envelope of the back end -/

/-- All registers at the cap `Mx`, except the templates `rB1`, `rZ`, the public key `14`, the
digits `17`, the corrected short part `18` and the key `19`. -/
def stdX (v14 v17 v18 v19 : ℕ) (r : Fin 64) : ℕ :=
  if r = rB1 then 1 else if r = rZ then Dc.N * Dc.K else if r = 14 then v14 else
    if r = 17 then v17 else if r = 18 then v18 else if r = 19 then v19 else Mx

section
variable (v14 v17 v18 v19 : ℕ)
theorem stdX_rB1 : stdX v14 v17 v18 v19 rB1 = 1 := by simp [stdX]
theorem stdX_rZ : stdX v14 v17 v18 v19 rZ = Dc.N * Dc.K := by simp [stdX]
theorem stdX_14 : stdX v14 v17 v18 v19 14 = v14 := by simp [stdX]
theorem stdX_17 : stdX v14 v17 v18 v19 17 = v17 := by simp [stdX]
theorem stdX_18 : stdX v14 v17 v18 v19 18 = v18 := by simp [stdX]
theorem stdX_19 : stdX v14 v17 v18 v19 19 = v19 := by simp [stdX]
theorem stdX_other (r : Fin 64) (h1 : r ≠ rB1) (h2 : r ≠ rZ) (h3 : r ≠ 14) (h5 : r ≠ 17)
    (h6 : r ≠ 18) (h4 : r ≠ 19) : stdX v14 v17 v18 v19 r = Mx := by
  simp [stdX, h1, h2, h3, h4, h5, h6]
end

theorem stdX_inputs (v14 v17 v18 v19 : ℕ) (h14 : v14 ≤ Mx) (h17 : v17 ≤ Mx) (h18 : v18 ≤ Mx)
    (h19 : v19 ≤ Mx) : RingInputs Mx Dc.N Dc.K (layout Mx Dc.N Dc.K (stdX v14 v17 v18 v19)) := by
  have hNK : Dc.N * Dc.K ≤ Mx := by rw [rkNK]; norm_num
  apply layout_inputs
  · intro r; unfold stdX; split_ifs
    · norm_num
    · exact hNK
    · exact h14
    · exact h17
    · exact h18
    · exact h19
    · exact le_rfl
  · exact hNK
  · rw [rkN]; norm_num
  · rw [rkK]; norm_num

theorem le_stdX (v14 v17 v18 v19 : ℕ) (c : Fin 64 → ℕ) (hc : ∀ r, c r ≤ Mx) (h1 : c rB1 ≤ 1)
    (hz : c rZ ≤ Dc.N * Dc.K) (h14 : c 14 ≤ v14) (h17 : c 17 ≤ v17) (h18 : c 18 ≤ v18)
    (h19 : c 19 ≤ v19) : c ≤ stdX v14 v17 v18 v19 := by
  intro r
  unfold stdX
  split_ifs with a1 a2 a3 a5 a6 a4
  · subst a1; exact h1
  · subst a2; exact hz
  · subst a3; exact h14
  · subst a5; exact h17
  · subst a6; exact h18
  · subst a4; exact h19
  · exact hc r

end AdvancedEncryption.ExpLUT.Prog.RedKeyT
