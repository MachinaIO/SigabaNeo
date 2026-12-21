import PE.ExpLUT.Practical.LDL
import PE.ExpLUT.Practical.PreimageSampling

/-!
Instantiate the one-row PMF with fixed-point canonical embeddings, rounded
LDL factors, a white grid, shifted rounding and sequential RNS gadget draws.
The statistical transfer isolates the analytic estimates still needed for
the chosen widths. All residuals below refer to the decoded spectral blocks.
-/
namespace AdvancedEncryption.ExpLUT.Practical.SpectralSampler

open PreimageSampling SigabaNeo.Lattices SigabaNeo.Foundations Cslib.Probability
open scoped ComplexConjugate ENNReal
noncomputable section
variable {p : Params}

structure Profile (p : Params) where
  ok : p.AlgOK
  gadget : GPV.Config p
  gadgetStd : ℚ
  gadgetPos : 0 < gadgetStd
  widthEq : gadget.s = Real.sqrt (2 * Real.pi) * gadgetStd
  roundingStd : ℚ
  roundingPos : 0 < roundingStd
  grid : ℕ
  seedCut : ℕ
  roundCut : ℕ
  tailIndex : ℕ
  /-- Quantized odd roots to the indicated powers. -/
  roots : Fin p.n → Fin p.n → ℂ
  /-- Ideal perturbation for the convolution argument. -/
  reference : Trap p → PMF (Column p)

variable (I : Input p) (P : Profile p)

def bits := P.gadget.f

def embed (v : Fin p.n → ℝ) (j : Fin p.n) : ℂ :=
  ∑ i, LDL.roundC (bits P) (P.roots j i * (v i : ℂ))

def block (j : Fin p.n) (k : Fin p.tau) (i : Fin p.mBar) : ℂ :=
  embed P (fun t => ((I.T i k t).valMinAbs : ℝ)) j

def square (s : ℚ) : ℝ :=
  FixedPoint.quantize (bits P) ((FixedPoint.quantize (bits P) (s:ℝ))^2)

def base := square P p.sigma - square P P.roundingStd
def bottom := base P - square P P.gadgetStd
def bottomRoot := FixedPoint.root (bits P) (bottom P)

def cross := FixedPoint.quantize (bits P) (-square P P.gadgetStd / bottomRoot P)

def alpha : ℝ :=
  let g := square P P.gadgetStd
  g + FixedPoint.quantize (bits P) (FixedPoint.quantize (bits P) (g*g) / bottom P)

def offline (j : Fin p.n) :=
  LDL.factor (bits P) (LDL.assemble (bits P) (base P) (alpha P) (block I P j))

abbrev Row (p : Params) := Fin p.mBar ⊕ Fin p.tau

def index (i : Row p) (j : Fin p.n) : Fin (p.mB * p.n) :=
  finProdFinEquiv (finSumFinEquiv i, j)

abbrev Seeds := Fin (p.mB * p.n) → ZMod (2 * P.seedCut + 1)

def white (x : Seeds P) (i : Row p) (j : Fin p.n) : ℂ :=
  embed P (fun k => FixedPoint.decode P.grid (x (index i k)).valMinAbs) j

def transformed (x : Seeds P) (i : Row p) (j : Fin p.n) : ℂ :=
  let q := LDL.roundC (bits P)
  let mul := LDL.times (bits P)
  match i with
  | .inr k => q (white P x (.inr k) j * bottomRoot P)
  | .inl a =>
    let F := offline I P j
    let w := ∑ k, mul (block I P j k a) (white P x (.inr k) j)
    q (w * cross P) + ∑ k,
      mul (LDL.scaled (bits P) (F.D k) (F.L k a)) (white P x (.inl k) j)

def centers (x : Seeds P) (i : Coordinate p) : ℤ :=
  let v := ∑ j, LDL.times (bits P) (conj (P.roots j i.2)) (transformed I P x i.1 j)
  FixedPoint.trunc (v.re / p.n * 2 ^ bits P)

def blockError (j : Fin p.n) :=
  LDL.frobenius (LDL.gram (bits P) (offline I P j))
    (LDL.covariance (base P) (alpha P) (block I P j))

def scheme : Scheme p where
  ok := P.ok
  d := p.mB * p.n
  m := 2 * P.seedCut + 1
  hm := ⟨by omega⟩
  seedStd := 2 ^ P.grid
  seedCut := P.seedCut
  bits := P.gadget.k
  transform := centers I P
  f := bits P
  width := Real.sqrt (2 * Real.pi) * P.roundingStd
  pos := by have := P.roundingPos; positivity
  roundCut := P.roundCut
  M := P.tailIndex
  transcript := GPV.transcript P.gadget
  gadgetStd := P.gadgetStd
  gadgetPos := P.gadgetPos
  perturbation := P.reference I.T
  residual := ∑ j, blockError I P j

def allowance (γ : ℝ) := p.n * LDL.totalError p.mBar p.tau (bits P) γ (base P) (alpha P)

structure Margin (γ s₁ : ℝ) : Prop where
  pos : 0 < γ
  bottom_pos : 0 < bottom P
  coeff : 0 ≤ alpha P
  bound : ∀ j, LDL.SpectralBound (block I P j) s₁
  gap : γ ≤ base P - alpha P * s₁^2
  precision : LDL.Ready p.mBar p.tau (bits P) γ (base P) (alpha P)

variable {γ s₁ : ℝ}

theorem setup (h : Margin I P γ s₁) :
    (∀ j i, γ/2 ≤ (offline I P j).D i) ∧ (scheme I P).residual ≤ allowance P γ := by
  have cert (j : Fin p.n) := LDL.trapdoor (bits P) h.coeff h.pos (h.bound j) h.gap h.precision
  refine ⟨fun j => (cert j).1, ?_⟩
  calc
    (scheme I P).residual ≤ ∑ _j : Fin p.n,
        LDL.totalError p.mBar p.tau (bits P) γ (base P) (alpha P) :=
      Finset.sum_le_sum (s := Finset.univ) fun j _ => (cert j).2.2
    _ = allowance P γ := by simp [allowance]

variable [NeZero p.q]

theorem exact_output {x : Column p} (hx : x ∈ (impl I (scheme I P)).support) :
    row I x = I.u := samplePre_exact I P.ok (finitePerturb (scheme I P))
      (GPV.transcript P.gadget) hx

variable (B : Budget)

/-- The residual here is computed by the transform's actual factors.
No estimate on the computed factors is required of the caller. -/
theorem transfer (h : Margin I P γ s₁) (e : Evidence I (scheme I P) B) :
    CloseTo (impl I (scheme I P)) (ideal I P.ok)
      (ENNReal.ofReal (cost (scheme I P) B (allowance P γ))) :=
  statistical_transfer I (scheme I P) B e (setup I P h).2

theorem failure (h : Margin I P γ s₁) (e : Evidence I (scheme I P) B)
    (fail : Column p → Prop) :
    prob (impl I (scheme I P)) fail ≤ prob (ideal I P.ok) fail +
      cost (scheme I P) B (allowance P γ) :=
  failure_transfer I (scheme I P) B e (setup I P h).2 fail

end
end AdvancedEncryption.ExpLUT.Practical.SpectralSampler
