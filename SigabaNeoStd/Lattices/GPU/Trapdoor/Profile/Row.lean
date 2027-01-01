import SigabaNeoStd.Lattices.Trapdoor.MP12.RowSampler
import SigabaNeoStd.Lattices.GPU.Trapdoor.Profile.Key

/-!
# Concrete profile for the rectangular Gaussian sampler

The discrete Gaussian draws in this module use exact probabilities. The
key tape, the public row, digit count, widths and bound on the number of
proposals use the constants from `GPU/Trapdoor/cuda/mp12.cuh`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Profile

open Cslib Cslib.Probability Matrix SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal Matrix
noncomputable section

variable {b w : ℕ}

def G (b : ℕ) : ℝ := 2 ^ (Nat.clog 2 (min b 2013265921) + 3)
def S (b : ℕ) : ℝ := G b * 2^18

theorem widths (hb : 2 ≤ b) (hc : 2013265921 ≤ b^w) :
    Profile 2013265921 b w (G b) 0 := by
  refine ⟨by norm_num, hb, hc, ?_⟩
  have h : ((min b 2013265921 : ℕ) : ℝ) ≤ 2 ^ Nat.clog 2 (min b 2013265921) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (min b 2013265921)
  rw [G, pow_add, amp]
  push_cast at h ⊢
  linarith

theorem degree_bound (hw : w ≤ 60) : flatRows (Fin 136 ⊕ Fin w) 1024 ≤ 2^20 := by
  simp only [flatRows, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  omega

theorem width_lower (hb : 2 ≤ b) : 16 ≤ G b := by
  have hc : 2013265921 ≤ b^(Nat.clog b 2013265921) := Nat.le_pow_clog hb _
  simpa [amp] using (widths hb hc).prefixRadix.width_ge

theorem profile_bound (hb : 2 ≤ b) (hw : w ≤ 60) (t : Trap 1024 136 w)
    (ht : ∀ j i l, |(t j i).coeffs l| ≤ (2 : ℤ)) :
    Gap (realM (flatFin (rowX t))) (S b) (G b) ∧
      ∑ i, rowGap (realM (flatFin (rowX t))) (S b) (G b) i ≤ 1/2 := by
  have hG := width_lower hb
  refine row_gap_and_mass (η := 2) t ht ?_ hG ?_
  · unfold S
    linarith
  · have h : (w : ℝ) ≤ 60 := by exact_mod_cast hw
    have e : (136:ℝ) * 1024 * (w * (1024:ℝ)) * (2:ℝ)^2 + w * (1024:ℝ) ≤ 2^35 := by
      linarith
    unfold S
    push_cast
    refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 2 * G b ^ 2)).trans_eq ?_
    ring

theorem preError_le (hw : w ≤ 60) :
    preError 0 (flatRows (Fin w) 1024) ≤ 1/2^172 := by
  have h : (w : ℝ) ≤ 60 := by exact_mod_cast hw
  simp only [preError, ε, flatRows, Fintype.card_prod, Fintype.card_fin]
  push_cast
  linarith

abbrev Public (w : ℕ) := Row 1024 136 w 2013265921
abbrev Secret (w : ℕ) := Trap 1024 136 w
abbrev Target := Negacyclic (ZMod 2013265921) 1024

def keyGen (b : ℕ) (r : KeyTape 1024 136 w 5 3) : Option (Public w × Secret w) :=
  trapGenWords 2 (rowGadget 1024 2013265921 b) r

theorem keyGen_uniform (b : ℕ) (hw : w ≤ 60) :
    CloseTo (((PMF.uniformOfFintype (KeyTape 1024 136 w 5 3)).map (keyGen b)).map
      (Option.map Prod.fst)) ((PMF.uniformOfFintype (Public w)).map some)
      (2^131 : ℝ≥0∞)⁻¹ :=
  public_closeTo_uniform hw _

/-- Public parameters and the key-generation event. -/
structure Generated (b : ℕ) (a : Public w) (t : Secret w) : Prop where
  base : 2 ≤ b
  cover : 2013265921 ≤ b^w
  digits : w ≤ 60
  generated : ∃ r, keyGen b r = some (a,t)

namespace Generated

abbrev Coordinates (w : ℕ) := ZV (flatRows (Fin 136 ⊕ Fin w) 1024)

variable {a : Public w} {t : Secret w} (h : Generated b a t)
include h

def drawDigits (v : Fin (flatRows Unit 1024) → ZMod 2013265921) :=
  sampleG (widths h.base h.cover) (digitOrder 1024 (Equiv.punitProd (Fin w))) v

theorem valid : Represents (flatFin (oneRow a)) (flatFin (rowX t))
    (SigabaNeo.Lattices.Trapdoor.MP12.gadget 2013265921 b
      (digitOrder 1024 (Equiv.punitProd (Fin w)))) :=
  (generated_row (η := 2) (b := b) h.generated.choose_spec).1

theorem budget : Gap (realM (flatFin (rowX t))) (S b) (G b) ∧
    ∑ i, rowGap (realM (flatFin (rowX t))) (S b) (G b) i ≤ 1/2 :=
  profile_bound h.base h.digits t (generated_row (η := 2) (b := b) h.generated.choose_spec).2

theorem acceptance : ENNReal.ofReal (3/5) ≤ h.budget.1.acceptProb :=
  h.budget.1.acceptProb_ge h.budget.2 (degree_bound h.digits)

theorem exhaustion : (1 - h.budget.1.acceptProb)^128 ≤ ENNReal.ofReal (1/2^160) :=
  h.budget.1.reject_all_le h.budget.2 (degree_bound h.digits)

/-- The mathematical sampler, before the proposal limit and finite scalar arithmetic. -/
def sample (u : Target) : PMF (Public w) :=
  ringSample (oneRow a) (rowX t) h.budget.1 (widths h.base h.cover)
    (Equiv.punitProd (Fin w)) (fun _ ↦ u)

theorem correct (u : Target) {z} (hz : z ∈ (h.sample u).support) :
    ∑ i, a i * z i = u :=
  congrFun (ringSample_correct (oneRow a) (rowX t) h.budget.1 (widths h.base h.cover)
    (Equiv.punitProd (Fin w)) (fun _ ↦ u) h.valid hz) ()

theorem close (u : Target) :
    CloseTo (h.sample u) (ringIdeal (oneRow a) (S b) h.budget.1.s_pos (fun _ ↦ u))
      (ENNReal.ofReal (1/2^172)) :=
  (ringSample_close (oneRow a) (rowX t) h.budget.1 (widths h.base h.cover)
    (Equiv.punitProd (Fin w)) (fun _ ↦ u) h.valid).mono (ENNReal.ofReal_le_ofReal (preError_le h.digits))

end Generated

end
end SigabaNeo.Lattices.GPU.Trapdoor.Profile
