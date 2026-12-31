import SigabaNeoStd.Lattices.GPU.Trapdoor.Offline

/-!
# Finite MP12 preimages

The output consists of signed integer coefficients or a failure. It
includes every exhausted tape and the 128-proposal cap. The reference
distribution uses only the public row, target and public base.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

open SigabaNeo.Lattices.Trapdoor.MP12.Profile Matrix
open scoped Matrix

variable {b w : ℕ} {a : Public w} {t : Secret w} (h : Generated b a t) (u : Target)

/-- Only accepted perturbations reach the online phase. -/
def samplePreLaw : PMF (Option (Generated.Coordinates w)) :=
  (offline h).bind (online (flatFin (oneRow a)) (flatFin (rowX t))
    (coeffOrder (fun _ : Unit ↦ u)) (digitLaw (widths h.base h.cover)))

theorem samplePre_correct {x : Generated.Coordinates w}
    (hx : some x ∈ (samplePreLaw h u).support) :
    ∑ i, a i * readMod (ι := Fin 136 ⊕ Fin w) (N := 1024) 2013265921 x i = u := by
  have hc := online_correct (flatFin (oneRow a)) (flatFin (rowX t))
    (coeffOrder (fun _ : Unit ↦ u)) h.valid (draw := digitLaw (widths h.base h.cover))
    (fun _ _ hz ↦ (digitLaw_support _ hz).1) _ hx
  rw [ringSyn] at hc
  exact congrFun (coeffOrder_inj hc) ()

theorem samplePre_decompose {x : Generated.Coordinates w}
    (hx : some x ∈ (samplePreLaw h u).support) :
    ∃ (p : Generated.Coordinates w) (z : ZV (flatRows (Fin w) 1024)),
      some p ∈ (offline h).support ∧ (∀ j, |(z j : ℝ)| ≤ 64 * G b) ∧
      x = p + flatFin (rowX t) *ᵥ z := by
  obtain ⟨y, hy, he⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
  cases y with
  | none => simp [online] at he
  | some p =>
    rw [online] at he
    obtain ⟨o, ho, he⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    cases o with
    | none => cases he
    | some z =>
      cases he
      exact ⟨p, z, hy, (digitLaw_support _ ho).2, rfl⟩

/-- A signed bound, before encoding or modular reduction. -/
theorem samplePre_bound {x : Generated.Coordinates w}
    (hx : some x ∈ (samplePreLaw h u).support) (i) :
    |(x i:ℝ)| ≤ 8 * S b + 2 * w * 1024 * 64 * G b := by
  obtain ⟨p, z, hy, hz, rfl⟩ := samplePre_decompose h u hx
  simp only [Pi.add_apply, Int.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (offline_support h hy i) (correction_bound h hz i))

theorem samplePre_fits {x : Generated.Coordinates w}
    (hx : some x ∈ (samplePreLaw h u).support) (i) : |x i| < 2^63 := by
  have hg := Geometric.G_le b
  have hw : (w:ℝ) ≤ 60 := by exact_mod_cast h.digits
  have hl := samplePre_bound h u hx i
  have hx' : |(x i:ℝ)| < 2^63 := by
    apply hl.trans_lt
    rw [S]
    have he : 8 * (G b * 2^18) + 2 * w * 1024 * 64 * G b ≤
        8 * ((2:ℝ)^34 * 2^18) + 2 * 60 * 1024 * 64 * 2^34 := by
      have : 0 ≤ G b := by unfold G; positivity
      gcongr
    exact he.trans_lt (by norm_num)
  exact_mod_cast hx'

theorem total_error (hw : w ≤ 60) :
    128 * (((136+w)*8:ℕ) * (1/2^168) + 1/2^188) + ENNReal.ofReal (1/2^160) +
      1024 * (1/2^165) + ENNReal.ofReal (1/2^172) ≤ ENNReal.ofReal (1/2^149) := by
  have h : (((136+w)*8:ℕ):ℝ≥0∞) ≤ 1568 := by
    exact_mod_cast (show (136+w)*8 ≤ 1568 by omega)
  have h1 : 128 * (((136+w)*8:ℕ) * (1/2^168) + 1/2^188:ℝ≥0∞) ≤
      128 * (1568 * (1/2^168) + 1/2^188) := by gcongr
  refine (add_le_add (add_le_add (add_le_add h1 le_rfl) le_rfl) le_rfl).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul]
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofReal]

/-- Conditional on any generated key, the whole sampler, including failure,
is within 2⁻¹⁴⁹ of the public discrete Gaussian on its syndrome coset. -/
theorem samplePre_close :
    ∃ d, cosetGauss (flatFin (oneRow a)) (coeffOrder (fun _ : Unit ↦ u))
        (S b) h.budget.1.s_pos = some d ∧
      CloseTo (samplePreLaw h u) (d.map some) (ENNReal.ofReal (1/2^149)) := by
  obtain ⟨d, hd, hc⟩ := (radix_preimage (widths h.base h.cover)
    (digitOrder 1024 (Equiv.punitProd (Fin w))) h.valid h.budget.1
    (coeffOrder (fun _ : Unit ↦ u))).2
  refine ⟨d, hd, ?_⟩
  have hp := online_close (flatFin (oneRow a)) (flatFin (rowX t))
    (coeffOrder (fun _ : Unit ↦ u)) (ref := h.drawDigits)
    (draw := digitLaw (widths h.base h.cover)) h.budget.1 (offline_close h)
    (digitLaw_close h)
  exact (hp.trans ((hc.mono (ENNReal.ofReal_le_ofReal (preError_le h.digits))).map some)).mono
    (total_error h.digits)

/-- The bound counts all failures, without conditioning on eventual success. -/
theorem samplePre_failure :
    samplePreLaw h u none ≤ ENNReal.ofReal (1/2^149) := by
  obtain ⟨d, _, hc⟩ := samplePre_close h u
  have he := hc {none}
  rwa [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
    Stream.map_some_none, zero_add] at he

/-- Changing the trapdoor while preserving the public row affects the
signed output law by at most twice the distance to the public Gaussian. -/
theorem samplePre_hides {t' : Secret w} (h' : Generated b a t') :
    CloseTo (samplePreLaw h u) (samplePreLaw h' u) (ENNReal.ofReal (1/2^148)) := by
  obtain ⟨d, hd, hc⟩ := samplePre_close h u
  obtain ⟨d', hd', hc'⟩ := samplePre_close h' u
  have : d = d' := Option.some.inj (hd.symm.trans hd')
  subst d'
  refine (hc.trans hc'.symm).mono ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end
end SigabaNeo.Lattices.GPU.Trapdoor
