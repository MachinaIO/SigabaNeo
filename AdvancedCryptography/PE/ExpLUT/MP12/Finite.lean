import PE.ExpLUT.MP12.Preimage
import SigabaNeoStd.Lattices.Trapdoor.MP12.Dyadic
import SigabaNeoStd.Lattices.Trapdoor.MP12.TapeLaw

/-!
# Finite Gaussian PE keys

The implemented distribution is the pushforward of the uniform tape. Every
outcome satisfies the key equation and the decryption bound, including the
scalar fallback after the last proposal. Both trapdoors give the same
public reference measure up to the stated statistical error.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.MP12

open Cslib Cslib.Probability SigabaNeo.Lattices SigabaNeo.Lattices.Trapdoor.MP12
open Dim Bounds Samplers
open scoped Matrix ENNReal

set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

theorem scalarLaw_eq (X : ℕ) :
    scalarLaw X = Dyadic.draw X (Dyadic.testLaw X) (Dyadic.retries X) :=
  Dyadic.readTape_law X

theorem scalarLaw_bound {X : ℕ} (z : ℤ) (hz : z ∈ (scalarLaw X).support) : z.natAbs ≤ Dyadic.W X := by
  rw [scalarLaw_eq] at hz
  have h := Dyadic.draw_abs _ hz
  rw [← Int.natCast_natAbs] at h
  exact Int.ofNat_le.mp h

theorem scalarLaw_close {X : ℕ} (hX : 224 ≤ X) :
    CloseTo (scalarLaw X) (scalar (Dyadic.width_ge X hX) 0) (ENNReal.ofReal (1/2^X)) := by
  rw [scalarLaw_eq]
  exact Dyadic.draw_close hX (Dyadic.testLaw_accurate X hX)

private theorem correction_bound (D : Dims) {T : TrapMatrix D} {B : ℕ}
    (h : ∀ k i, cnorm (T k i) ≤ B) (v : Fin (setting D).E.W → Rg D) (k : KColt D) :
    cnorm (correction D T v k) ≤ flatRows (ZI D) D.N * B := by
  unfold correction
  simpa only [Nat.mul_one] using Wide.mul_bound T (decK D v) h
    (fun i ↦ (normD D).nrm_digit (v i.1) i.2) k

private theorem project_spec (D : Dims) {t X B : ℕ} {T : TrapMatrix D} (pk : MPKt D t)
    (f : BP (Pos t)) (hx : IsTrap (helperMap D) pk f T)
    (hb : ∀ k i, cnorm (T k i) ≤ B) (hX : 224 ≤ X)
    (hB : 8 * (↑(flatRows (ZI D) D.N * B) : ℝ) ≤ 1/2^X * Dyadic.width X) :
    (∀ z ∈ (finiteLaw D pk f X T).support,
      ValidKey (helperMap D) pk f z ∧ ∀ i, cnorm (z i) ≤ Dyadic.W X + flatRows (ZI D) D.N * B) ∧
    CloseTo (finiteLaw D pk f X T)
      (ringIdeal (keyMat (helperMap D) pk f) (Dyadic.width X)
        (by linarith [Dyadic.width_ge X hX]) (keyTarget pk))
      (ENNReal.ofReal (3 * flatRows (KColt D) D.N * (1/2^X))) := by
  have he := correction_syn D pk f hx
  have hs := correction_bound D hb
  constructor
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact Wide.ringProject_spec _ _ (keyTarget pk) he hs (Wide.perturbation_short scalarLaw_bound hp)
  · apply (Wide.ringProject_close _ _ (keyTarget pk) he hs (Dyadic.width_ge X hX)
      (by positivity : (0:ℝ) ≤ 1/2^X)
      ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))) hB (scalarLaw_close hX)).mono
    suffices ∀ m : ℕ, m * ENNReal.ofReal (1 / 2 ^ X) + (ENNReal.ofReal (m * (1 / 2 ^ X)) +
        ENNReal.ofReal (m * (1 / 2 ^ X))) ≤ ENNReal.ofReal (3 * m * (1 / 2 ^ X)) from
      this (flatRows (KColt D) D.N)
    intro m
    rw [show (3:ℝ)*m*(1/2^X) = m*(1/2^X) + (m*(1/2^X)+m*(1/2^X)) by ring,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

variable (S κ : ℕ)

private def shiftCap := flatRows (ZI (dims S κ)) (dims S κ).N * 2^shiftBits S κ

theorem shift_le : shiftCap S κ ≤ 2^(5 * E S κ + shiftBits S κ) :=
  pmul (flatRows_ZI_le S κ) le_rfl

theorem shift_width :
    8 * (shiftCap S κ : ℝ) ≤ (1/2^level S κ) * keyWidth S κ := by
  have h : 3 + (5 * E S κ + shiftBits S κ) ≤ level S κ * level S κ := by
    have h₁ := E_le_unit S κ
    have h₂ := sixteen_le_unit S κ
    unfold level shiftBits
    nlinarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  apply le_trans _ (keyWidth_ge S κ)
  exact_mod_cast pmul (pmono (pmul (show 8 ≤ 2^3 by decide) (shift_le S κ)) h) le_rfl

theorem key_bound : Dyadic.W (level S κ) + shiftCap S κ ≤ 2^(keyBits S κ - 1) := by
  have hE := E_le_unit S κ
  have hu := sixteen_le_unit S κ
  have h : 5 * E S κ + shiftBits S κ ≤ Dyadic.B (level S κ) := by
    unfold Dyadic.B level shiftBits
    nlinarith
  have h' : Dyadic.B (level S κ) + 1 + 1 ≤ keyBits S κ := by
    unfold Dyadic.B level keyBits
    nlinarith
  exact pmono (padd le_rfl (pmono (shift_le S κ) h)) (by omega)

def finiteError : ℝ≥0∞ := ENNReal.ofReal (1 / 2^(64*κ))

private theorem loss_le :
    ENNReal.ofReal (3 * flatRows (KColt (dims S κ)) (dims S κ).N * (1/2^level S κ)) ≤ finiteError κ := by
  apply ENNReal.ofReal_le_ofReal
  have hm : (flatRows (KColt (dims S κ)) (dims S κ).N : ℝ) ≤ (2:ℝ)^(9*E S κ) := by
    exact_mod_cast flatRows_KI_le S κ
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ (2:ℝ)^2 * 2^(9*E S κ) * 2^(64*κ) := by gcongr; norm_num
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      have h₁ := E_le_unit S κ
      have h₂ : 16*(κ+1) ≤ unit S κ := Nat.mul_le_mul_right _ (by omega : 16 ≤ addr S + 16)
      unfold level
      omega

variable (mpk : MPKt (dims S κ) κ) (F : BP (Pos κ))

def KeyOK (z : Keyt (dims S κ)) : Prop :=
  ValidKey (helperMap (dims S κ)) mpk F z ∧ ∀ i, cnorm (z i) ≤ 2^(keyBits S κ - 1)

theorem finiteLaw_spec {T : TrapMatrix (dims S κ)} (hs : Short S κ T)
    (hx : IsTrap (helperMap (dims S κ)) mpk F T) :
    (∀ z ∈ (finiteLaw (dims S κ) mpk F (level S κ) T).support, KeyOK S κ mpk F z) ∧
      CloseTo (finiteLaw (dims S κ) mpk F (level S κ) T)
        (publicKeyLaw S κ mpk F) (finiteError κ) := by
  obtain ⟨hg,he⟩ := project_spec (dims S κ) mpk F hx hs (level_ge S κ) (shift_width S κ)
  refine ⟨fun z hz ↦ ?_, he.mono (loss_le S κ)⟩
  obtain ⟨hv,hb⟩ := hg z hz
  exact ⟨hv, fun i ↦ (hb i).trans (key_bound S κ)⟩

theorem realLaw_spec {v : MPKt (dims S κ) κ × MSKt (dims S κ) κ}
    (hv : v ∈ (setupLaw (setting (dims S κ)) (Wb (dims S κ)) (Jh (dims S κ)) (Pos κ)
      (χT S κ)).support) :
    (∀ z ∈ (realLaw (dims S κ) (level S κ) v.2 F).support, KeyOK S κ v.1 F z) ∧
      CloseTo (realLaw (dims S κ) (level S κ) v.2 F) (publicKeyLaw S κ v.1 F) (finiteError κ) := by
  obtain ⟨he, _, ht⟩ := mem_support_setupLaw hv
  rw [realLaw, he]
  exact finiteLaw_spec S κ v.1 F (cnorm_realX_le S κ v.2.T
    (fun w c ↦ bitLaw_short S κ _ (ht w c))) (isTrap_realX_of_setupLaw _ hv F)

variable (w : ℕ) (P : PubData (setting (dims S κ)) (Wb (dims S κ)) (Jh (dims S κ)))
  (x : Pos κ → ℕ) (zr : PrI (setting (dims S κ)) (Pos κ) → Wb (dims S κ) → Bool)
  (core : Core (setting (dims S κ)) (Wb (dims S κ)) (Jh (dims S κ)))
  (fl : FloodV (setting (dims S κ)) (Pos κ))

theorem simLaw_spec (hF : F.WF (setting (dims S κ)).E.W) (hw : F.w = w)
    (ht : F.T ≤ κ) (hx : ∀ t, x t < F.nsym) (hFx : F.eval x = 1) :
    let v := view2 (helperMap (dims S κ)) w P x zr core fl
    let R := simKey (helperMap (dims S κ)) v.1 F v.2 x (progOf zr)
    (∀ z ∈ (simLaw (dims S κ) v.1 F (level S κ) R).support, KeyOK S κ v.1 F z) ∧
      CloseTo (simLaw (dims S κ) v.1 F (level S κ) R)
        (publicKeyLaw S κ v.1 F) (finiteError κ) := by
  let v := view2 (helperMap (dims S κ)) w P x zr core fl
  exact finiteLaw_spec S κ v.1 F (cnorm_simXFull_le S κ v.1 v.2 F ht x zr)
    (isTrap_redX _ w (lemma8D _) F hF hw P x hx hFx zr core fl)

end AdvancedCryptography.ExpLUT.MP12
end
