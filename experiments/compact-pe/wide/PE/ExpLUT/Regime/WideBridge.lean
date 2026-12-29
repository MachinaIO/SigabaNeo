import PE.ExpLUT.Regime.Bridge
import PE.ExpLUT.Regime.WideProjection

/-!
# Projecting decoded ExpLUT instances

The full pair projection retains all plain rows. An ExpLUT instance with a smaller
gadget also needs fewer *plain* samples for B and the second halves of the helpers.
This adapter selects those columns after the original Bridge decoder, so it works
directly on the original registry parameters and word format.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Bridge.Wide

open SigabaNeo.Lattices Cslib Cslib.Probability

section Instances

variable {R : Type} [CommRing R] {S T : Setting R} {W J : Type}
  (f : Fin T.τ → Fin S.τ)

/-- Restrict the gadget columns of B and both halves of each helper in lockstep. -/
def restrictInst (v : CircInst S W J) : CircInst T W J :=
  ⟨v.aB ∘ Sum.map id f, v.vB ∘ Sum.map id f, v.ad, v.vd,
    fun j => v.aH j ∘ Prod.map id f, fun j => v.vH j ∘ Prod.map id f⟩

variable [Fintype R] [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
private theorem restrict_helpers (hf : Function.Injective f) (d : PMF R) :
    (iidFam d J (Col S.τ)).map (fun a j => a j ∘ Prod.map id f) = iidFam d J (Col T.τ) := by
  unfold iidFam iidLaw
  rw [← PMF.pi_map (fun _ : J => PMF.pi fun _ : Col S.τ => d)
    (fun _ a => a ∘ Prod.map id f)]
  simp only [pi_restrict d _ (Function.injective_id.prodMap hf)]

private theorem restrict_uniform_helpers (hf : Function.Injective f) :
    (PMF.uniformOfFintype (J → Col S.τ → R)).map (fun a j => a j ∘ Prod.map id f) =
      PMF.uniformOfFintype (J → Col T.τ → R) := by
  simpa only [iidFam, iidLaw, PMF.pi_uniformOfFintype] using
    restrict_helpers (J := J) f hf (PMF.uniformOfFintype R)

theorem restrict_circReal (hf : Function.Injective f) (M : HelperMap S J) (L : HelperMap T J)
    (hg : ∀ i, S.D.g (f i) = T.D.g i)
    (hσ : ∀ j s, S.E.σ (S.idx (M.je j)) s = T.E.σ (T.idx (L.je j)) s) (χs χ : PMF R) :
    (circReal S W J M χs χ).map (restrictInst (T := T) f) = circReal T W J L χs χ := by
  have hb := Function.injective_id (α := W) |>.sumMap hf
  have he : (iidLaw χ (BCol W S.τ)).map (fun a => a ∘ Sum.map id f) =
      iidLaw χ (BCol W T.τ) := pi_restrict χ _ hb
  have hG (c : Col T.τ) : S.G 0 (Prod.map id f c) = T.G 0 c := by
    simp only [G_apply, Prod.map_fst, Prod.map_snd, hg, id_eq]
  unfold circReal
  simp only [← uniform_restrict (X := R) _ hb, ← restrict_uniform_helpers (J := J) f hf,
    ← he, ← restrict_helpers (J := J) f hf χ, PMF.map_bind, PMF.bind_map, PMF.map_comp,
    Function.comp_def, restrictInst, Pi.add_apply, Pi.smul_apply, hG, hσ]
  rfl

theorem restrict_circUnif (hf : Function.Injective f) :
    (circUnif S W J).map (restrictInst (T := T) f) = circUnif T W J := by
  have hb := Function.injective_id (α := W) |>.sumMap hf
  unfold circUnif
  simp only [← uniform_restrict (X := R) _ hb, ← restrict_uniform_helpers (J := J) f hf,
    PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, restrictInst]

end Instances

section Pinned

open Dim

variable (D : Dims) (T : Setting (Rg D)) (h : ℕ) (hh : 0 < h) (fit : h * T.τ ≤ D.K)

/-- Same decoder on all words, followed by the PE column selection. -/
def decodeInst (w : List Bool) : CircInst T (Wb D) (Jh D) :=
  restrictInst (S := setting D) (T := T) (digit (circP D) h T.τ hh fit) (Bridge.decode D w)

theorem decodeInst_enc (v : CInst D) :
    decodeInst D T h hh fit (enc D v) =
      restrictInst (T := T) (digit (circP D) h T.τ hh fit) v := by
  rw [decodeInst, decode_enc]

/-- Use the original registry with any gadget implementing the indicated powers and
the same helper actions. The identities relate two deterministic implementations. -/
theorem realLaw_decodeInst (L : HelperMap T (Jh D))
    (hg : ∀ i, T.D.g i = algebraMap (ZMod D.q) (Rg D) (2 ^ (h * i.val)))
    (hσ : ∀ j s, (setting D).E.σ ((setting D).idx (je D j)) s = T.E.σ (T.idx (L.je j)) s) :
    (CircularRingLWE.realLaw (circP D)).map (decodeInst D T h hh fit) =
      circReal T (Wb D) (Jh D) L (χcbd D) (χcbd D) := by
  rw [realLaw_circP, PMF.map_comp]
  simp only [Function.comp_def, decodeInst_enc]
  exact restrict_circReal (S := setting D) (T := T) _ (digit_injective (circP D) h T.τ hh fit)
    (helperMap D) L (fun i => (hg i).symm) hσ _ _

theorem idealLaw_decodeInst :
    (CircularRingLWE.idealLaw (circP D)).map (decodeInst D T h hh fit) =
      circUnif T (Wb D) (Jh D) := by
  rw [idealLaw_circP, PMF.map_comp]
  simp only [Function.comp_def, decodeInst_enc]
  exact restrict_circUnif (S := setting D) (T := T) _ (digit_injective (circP D) h T.τ hh fit)

/-- The proposed logarithmic stride divides the existing modulus length exactly,
including at zero input length. -/
theorem dims_fit (S κ : ℕ) :
    0 < logUnit S κ ∧ (dims S κ).K = logUnit S κ * (8 * Dim.unit S κ) := by
  constructor
  · unfold logUnit
    omega
  · change 8 * (Dim.unit S κ * logUnit S κ) = _
    rw [← Nat.mul_assoc, Nat.mul_comm _ (logUnit S κ)]

end Pinned

end AdvancedCryptography.ExpLUT.Bridge.Wide

end
