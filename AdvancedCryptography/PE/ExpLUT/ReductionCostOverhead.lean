import PE.ExpLUT.ReductionCostHandle
import PE.ExpLUT.ReductionCostSetup

/-!
# A polynomial envelope for the whole reduction

The handler has degree nine in the adversary's cost. The most expensive part of the
transformation in this bound is the description, with three more powers of that cost.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Cost

open SigabaNeo.Circuit.Polynomial

def overhead (M D : ℕ) : ℕ :=
  1 + M * (3 * M + 3) + (16 + 2 * M) + (1 + D + (2 * M + 3) * allowance M) +
    (1 + 2 * allowance M) + 5 * (factor M D + 1) * (M + 1) ^ 2 * M + factor M D * M +
    20 * (factor M D + 1) * (M + 1) ^ 3 + 2 * (M * M)

private theorem coeff (n : ℕ) : Poly 0 (fun _ ↦ n) := .const n

theorem overhead_poly {f g : Point → ℕ} (hf : Poly 1 f) (hg : Poly 8 g) :
    Poly 12 (fun p ↦ overhead (f p) (g p)) := by
  have ha := allowance_poly hf
  have hp := factor_poly hf hg
  have hbuf := hf.mul (((coeff 3).mul hf).add (.const 3))
  have hio := (Est.const 16).add ((coeff 2).mul hf)
  have hset := ((Est.const 1).add (hg.mono (l := 9) (by decide))).add
    ((((coeff 2).mul hf).add (.const 3)).mul ha)
  have hsel := (Est.const 1).add ((coeff 2).mul ha)
  have hbody := (((coeff 5).mul (hp.add (.const 1))).mul ((hf.add (.const 1)).pow 2)).mul hf
  have hwork := hp.mul hf
  have hdesc := ((coeff 20).mul (hp.add (.const 1))).mul ((hf.add (.const 1)).pow 3)
  have h0 := (Est.const 1).add (hbuf.mono (l := 12) (by decide))
  have h1 := (h0.add (hio.mono (by decide))).add (hset.mono (by decide))
  have h2 := (h1.add (hsel.mono (by decide))).add hbody
  exact ((h2.add (hwork.mono (by decide))).add hdesc).add
    (((coeff 2).mul (hf.mul hf)).mono (by decide))

end AdvancedCryptography.ExpLUT.Red.Cost
