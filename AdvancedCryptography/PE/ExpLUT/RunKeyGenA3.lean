import SigabaNeoStd.Circuit.RingOps.Calls
import PE.ExpLUT.RunKeyGenA2

/-!
# Part A of `keyGen`: the nodes

The size environment for the nodes of `keyMidA` and its stability under loop bindings.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGA

open SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Matrix
open AdvancedCryptography.ExpLUT.Arch

/-! ### Environments -/

/-- The sizes of an environment, in terms of the dimensions. -/
structure EnvA (D : Dims) (κ : ℕ) (env : String → ℕ) : Prop where
  N : env "N" = D.N
  K : env "K" = D.K
  C2 : env "C2" = 2 * D.K
  M4 : env "M4" = 4 * D.K
  G4 : env "G4" = 4 * D.K * D.K
  AD : env "AD" = 16 * D.K ^ 3
  W : env "W" = 2 ^ D.b
  b : env "b" = D.b
  oA0 : env "oA0" = oA0 D κ
  oAin : env "oAin" = oAin D κ
  oAaut : env "oAaut" = oAaut D κ
  oH : env "oH" = oH D
  P : env "P" = Arch.oAaut D κ + D.b * (16 * D.K ^ 3) + 2

theorem envA_bind {D : Dims} {κ : ℕ} {env : String → ℕ} (h : EnvA D κ env) {x : String}
    (hx : x = "i" ∨ x = "t" ∨ x = "j") (k : ℕ) : EnvA D κ (bindVar env x k) := by
  have e : ∀ y, y ≠ "i" → y ≠ "t" → y ≠ "j" → bindVar env x k y = env y := by
    intro y h1 h2 h3
    unfold bindVar
    rw [if_neg]
    rcases hx with rfl | rfl | rfl <;> assumption
  exact ⟨(e _ (by decide) (by decide) (by decide)).trans h.N,
    (e _ (by decide) (by decide) (by decide)).trans h.K,
    (e _ (by decide) (by decide) (by decide)).trans h.C2,
    (e _ (by decide) (by decide) (by decide)).trans h.M4,
    (e _ (by decide) (by decide) (by decide)).trans h.G4,
    (e _ (by decide) (by decide) (by decide)).trans h.AD,
    (e _ (by decide) (by decide) (by decide)).trans h.W,
    (e _ (by decide) (by decide) (by decide)).trans h.b,
    (e _ (by decide) (by decide) (by decide)).trans h.oA0,
    (e _ (by decide) (by decide) (by decide)).trans h.oAin,
    (e _ (by decide) (by decide) (by decide)).trans h.oAaut,
    (e _ (by decide) (by decide) (by decide)).trans h.oH,
    (e _ (by decide) (by decide) (by decide)).trans h.P⟩

theorem envA_base (S κ : ℕ) : EnvA (dims S κ) κ (envG S κ) := by
  have hBC := env_BC S κ
  have hK := envD_K S κ
  have hmb := envD_mb S κ
  have hb := envD_b S κ
  have hC2 := env_C2 S κ
  have hM4 := env_M4 S κ
  have hAD := env_AD S κ
  have hJ2 := env_J2 S κ
  have hoH := env_oH S κ
  have hoa := env_oa S κ
  have hoA0 := env_oA0 S κ
  have hoAin := env_oAin S κ
  have hoAaut := env_oAaut S κ
  have hod := env_od S κ
  have hP := env_P S κ
  refine ⟨envD_N S κ, hK, by rw [hC2, hK], by rw [hM4, hK], by rw [env_G4, hK],
    by rw [hAD, hK]; ring, envD_W S κ, hb, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hoA0, hoa, hoH, hBC, hJ2, hM4, hC2, hK, hmb, hb]; simp only [oA0, oa, C2, J2, M4, oH, BC]
  · rw [hoAin, hoA0, hoa, hoH, hBC, hJ2, hM4, hC2, hK, hmb, hb]; simp only [oAin, M4, oA0, oa, C2, J2, M4, oH, BC]
  · rw [hoAaut, hoAin, hoA0, hoa, hoH, hBC, hJ2, hM4, hC2, hAD, hK, hmb, hb]
    simp only [oAaut, AD_pow, oAin, M4, oA0, oa, C2, J2, oH, BC]
  · rw [hoH, hBC, hK, hmb]; rfl
  · rw [hP, hod, hoAaut, hoAin, hoA0, hoa, hoH, hBC, hJ2, hM4, hC2, hAD, hK, hmb, hb]
    simp only [oAaut, AD_pow, oAin, M4, oA0, oa, C2, J2, oH, BC]

theorem idx_nil (κ : ℕ) (env : String → ℕ) (b : Size) :
    ({ base := b, terms := [] } : Index).eval κ env = b.eval κ env := by
  simp [Index.eval]

end AdvancedCryptography.ExpLUT.Arch.KGA
