import PE.ExpLUT.PackedRow
import PE.ExpLUT.Laws

/-!
# Correctness with only the retained encryption coins

Include rejection of the key attempt in the failure event. Every non-rejected
key works for the transmitted payload, with the discarded coordinates set to
zero by the receiver.
-/

namespace AdvancedCryptography.ExpLUT.PublicRow
open SigabaNeo.Lattices Matrix

variable {R : Type} [CommRing R] [Fintype R] {S : Setting R} {Wb J Pos : Type}
  [Fintype Wb] [Fintype J] [Fintype Pos]

theorem packed_fail_le [DecidableEq R] (N : NormSpec S) (h8 : Lemma8 S) (M : HelperMap S J)
    {w : ℕ} (half : R) (mpk : MPK S Wb J Pos) (F : BP Pos) (hF : F.WF S.E.W) (hw : F.w = w)
    (x : Pos → ℕ) (hx : ∀ t, x t < F.nsym) (hFx : F.eval x = 0) (m : R)
    {χs χ χfl : PMF R} {Bχ Bfl K : ℕ} (hD : 1 ≤ S.gfac)
    (hχ : ∀ a ∈ χ.support, N.nrm a ≤ Bχ) (hfl : ∀ a ∈ χfl.support, N.nrm a ≤ Bfl)
    (Big Small : Finset (PIdx Wb J S.τ S.E.W → R)) (hBig : Big.Nonempty)
    (dec : (Fin S.E.W → R) → ZIdx S.τ S.E.W → R) (hdec : ∀ y, gadZ (dec y) = y)
    (T : (ZIdx S.τ S.E.W → R) → PIdx Wb J S.τ S.E.W → R) (hT : GoodTrap M (key M mpk) F T)
    (hcov : ∀ x ∈ Small, ∀ y, x + T (dec y) ∈ Big)
    (hSmall : ∀ v ∈ Small, RowBnd N v K) (hdecK : ∀ y, RowBnd N (dec y) K)
    {Msg : Type} [DecidableEq Msg] (decode : R → Msg) (mm : Msg)
    (hdecode : ∀ e, N.nrm e ≤ corrBound S Wb J F.T Bχ Bfl K → decode (half * m + e) = mm) :
    ((keyLaw Big Small hBig dec M (key M mpk) F T).bind fun o =>
        ((encCoinsLaw S Wb J Pos χs χ χfl).map randomness).map fun r =>
          decide (decrypt decode M (key M mpk) F (keyOfOutput o) (restore (send M w half (pack mpk) x m r)) = mm)) false ≤
      keyLaw Big Small hBig dec M (key M mpk) F T none := by
  rw [PMF.bind_apply, tsum_eq_single none]
  · exact mul_le_of_le_one_right' (PMF.coe_le_one _ _)
  · intro o ho
    cases o with
    | none => exact absurd rfl ho
    | some v =>
      by_cases hv : some v ∈ (keyLaw Big Small hBig dec M (key M mpk) F T).support
      · refine mul_eq_zero_of_right _ ?_
        rw [PMF.map_comp, PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun r => ?_
        by_cases hrs : r ∈ (encCoinsLaw S Wb J Pos χs χ χfl).support
        · have hc := decrypt_correct_of_mem_support h8 M half (key M mpk) F hF hw x hx hFx m (coins r) hD
            (coins_bound (coinBounds_of_mem_support N hχ hfl hrs)) Big Small hBig dec hdec T hT hcov hSmall
            hdecK v hv decode mm hdecode
          simp only [Function.comp_apply, restore_send, expand_pack]
          simp [hc]
        · simp [(PMF.apply_eq_zero_iff _ _).mpr hrs]
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hv]


theorem real_good (M : HelperMap S J) (p : MPK S Wb J Pos) (F : BP Pos)
    (T : Matrix Wb (Fin S.τ) R) (hT : TrapOK p T) : GoodTrap M (key M p) F (realTrap T) :=
  realTrap_good M (key M p) F T hT

theorem trial_le [DecidableEq R] (N : NormSpec S) (h8 : Lemma8 S) (M : HelperMap S J)
    {w : ℕ} (half : R) (mpk : MPK S Wb J Pos) (F : BP Pos) (hF : F.WF S.E.W) (hw : F.w = w)
    (x : Pos → ℕ) (hx : ∀ t, x t < F.nsym) (hFx : F.eval x = 0) (m : R)
    {χs χ χfl : PMF R} {Bχ Bfl K : ℕ} (hD : 1 ≤ S.gfac)
    (hχ : ∀ a ∈ χ.support, N.nrm a ≤ Bχ) (hfl : ∀ a ∈ χfl.support, N.nrm a ≤ Bfl)
    (Big Small : Finset (PIdx Wb J S.τ S.E.W → R)) (hBig : Big.Nonempty)
    (dec : (Fin S.E.W → R) → ZIdx S.τ S.E.W → R) (hdec : ∀ y, gadZ (dec y) = y)
    (T : (ZIdx S.τ S.E.W → R) → PIdx Wb J S.τ S.E.W → R) (hT : GoodTrap M (key M mpk) F T)
    (hcov : ∀ x ∈ Small, ∀ y, x + T (dec y) ∈ Big)
    (hSmall : ∀ v ∈ Small, RowBnd N v K) (hdecK : ∀ y, RowBnd N (dec y) K)
    {Msg : Type} [DecidableEq Msg] (decode : R → Msg) (mm : Msg)
    (hdecode : ∀ e, N.nrm e ≤ corrBound S Wb J F.T Bχ Bfl K → decode (half * m + e) = mm) :
    ((keyLaw Big Small hBig dec M (expand M (pack mpk)) F T).bind fun o =>
        (((encCoinsLaw S Wb J Pos χs χ χfl).map randomness).map
          (send M w half (pack mpk) x m)).map fun c =>
          decide (decrypt decode M (expand M (pack mpk)) F (keyOfOutput o) (restore c) = mm)) false ≤
      keyLaw Big Small hBig dec M (key M mpk) F T none := by
  have h := packed_fail_le (χs := χs) N h8 M half mpk F hF hw x hx hFx m hD hχ hfl
    Big Small hBig dec hdec T hT hcov hSmall hdecK decode mm hdecode
  simp only [expand_pack, PMF.map_comp, Function.comp_def] at h ⊢
  exact h

end AdvancedCryptography.ExpLUT.PublicRow
