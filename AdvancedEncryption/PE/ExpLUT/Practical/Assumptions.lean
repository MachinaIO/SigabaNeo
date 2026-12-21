import PE.ExpLUT.Practical.Params
import SigabaNeoStd.Lattices.CircularRingLWE

/-!
Section 6.2 and Appendix B. These are decision problems, with no assertion of
hardness and no change to LayerFamily.registry. A claim must supply an indexed
schedule, including the hybrid programming and preimage algorithms and the
admissible query transcript. A single benchmark has no asymptotic strength.
-/
namespace AdvancedEncryption.ExpLUT.Practical

open SigabaNeo SigabaNeo.Lattices Cslib Cslib.Probability Turing.MultiTapeTM
noncomputable section

/-- Coefficients of a polynomial in the negacyclic quotient. -/
abbrev Poly (n m : ℕ) := Fin n → ZMod m

/-- The mxx standard deviation convention converted to the lattice width.
The game uses the mathematical discrete Gaussian before sampler truncation. -/
def noise (m : ℕ) (σ : ℚ) : PMF (ZMod m) :=
  let s := Real.sqrt (2 * Real.pi) * σ
  if h : 0 < s then (gaussZ s h).map fun z => (z : ZMod m)
  else PMF.pure 0

/-- The tower-major CRT gadget, represented in [0,q) before lifting to Q. -/
def crtWeight (p : Params) (j : ℕ) : ℕ :=
  let d := p.digitsPerLimb
  let l := p.qPrimes[j / d]?.getD 1
  let c := p.q / l
  c * ((c : ZMod l)⁻¹).val * p.betaG ^ (j % d) % p.q

/-- Real-valued counterpart of the statistical branch in mxx sampler/bounds.rs.
The spectral failure parameter is 1/1024. No simulation trapdoor term enters. -/
def trapdoorOnlyWidth (p : Params) : ℝ :=
  let t : ℝ := p.sigmaT
  let s₁ := t * Real.sqrt p.n *
    (Real.sqrt p.mBar + Real.sqrt p.tau + Real.sqrt (Real.log (512 * (p.n : ℝ))))
  let c := ((p.betaG : ℝ) + 1) * t
  Real.sqrt (c ^ 2 * (1 + s₁ ^ 2) + t ^ 2)

/-- Compare at the resolution of the hard key cutoff, allowing the decimal
implementation and the ideal formula to differ inside that interval. -/
def TrapdoorWidthOK (p : Params) : Prop :=
  let y := 13 * trapdoorOnlyWidth p / 2
  (p.keyCutoff : ℝ) ≤ y ∧ y < (p.keyCutoff : ℝ) + 1

structure Instance where
  p : Params
  valid : p.AlgOK
  positive : 0 < p.Q
  qPositive : 0 < p.q
  pPositive : 0 < p.p
  relaxed : p.sigmaFl = p.sigmaChi
  keyWidth : TrapdoorWidthOK p

namespace Instance
variable (x : Instance)

/-- Plain samples comprise B, d and the second halves of the helper rows.
The error law below is sampled directly with the converted real width. -/
def plain : ℕ := x.p.mB + 1 + x.p.tau * x.p.helperIndices.length

def rows : ℕ := x.plain + x.p.tau * x.p.helperIndices.length

def shift (s : Poly x.p.n x.p.Q) : Fin x.rows → Poly x.p.n x.p.Q :=
  Fin.addCases (fun _ => 0) fun t =>
    let ij := (finProdFinEquiv (m := x.p.tau) (n := x.p.helperIndices.length)).symm t
    (crtWeight x.p ij.1 : ZMod x.p.Q) •
      autCoeffs x.p.n (x.p.helperIndices.get ij.2) s

/-- Appendix B, H3 to H4. All samples use the same ternary secret. -/
def circularLaw (real : Bool) : PMF (List Bool) := do
  let _ : NeZero x.p.Q := ⟨x.positive.ne'⟩
  let s ← sampleMat (ModuleLWE.coeffLaw x.p.Q (.bounded 1)) 1 x.p.n
  let A ← PMF.uniformOfFintype (Matrix (Fin x.rows) (Fin 1) (Poly x.p.n x.p.Q))
  let e ← sampleMat (noise x.p.Q x.p.sigmaChi) x.rows x.p.n
  let u ← PMF.uniformOfFintype (Fin x.rows → Poly x.p.n x.p.Q)
  return Crypto.ModuleLWE.encodeSample
    (A, if real then Crypto.ModuleLWE.sample A s e - x.shift (s 0) else u)

end Instance

abbrev Anchor (p : Params) := Fin 2 → Fin p.mB → Poly p.n p.Q
abbrev Trap (p : Params) := Fin p.mBar → Fin p.tau → Poly p.n p.q
abbrev Inputs (p : Params) := Fin (p.ell * (2 * p.tau)) → Poly p.n p.q

/-- Appendix B TrapGen. Lift both rows by independent centered residues. -/
def trapGen (x : Instance) : PMF (Anchor x.p × Trap x.p) := do
  let p := x.p
  let _ : NeZero p.q := ⟨x.qPositive.ne'⟩
  let _ : NeZero p.p := ⟨x.pPositive.ne'⟩
  let a ← PMF.uniformOfFintype (Fin p.mBar → Poly p.n p.q)
  let t ← sampleMat (noise p.q p.sigmaT) (p.mBar * p.tau) p.n
  let T : Trap p := fun i j => t (finProdFinEquiv (i,j))
  let top : Fin p.mB → Poly p.n p.q := Fin.addCases a fun j =>
    (fun k => if k.val = 0 then (crtWeight p j : ZMod p.q) else 0) -
      ∑ i, negacyclicMul (a i) (T i j)
  let bot ← PMF.uniformOfFintype (Fin p.mB → Poly p.n p.q)
  let r ← PMF.uniformOfFintype (Fin 2 → Fin p.mB → Poly p.n p.p)
  return (fun u j k => (p.p : ZMod p.Q) * ((if u = 0 then top else bot) j k).val +
    ((r u j k).valMinAbs : ZMod p.Q), T)

/-- Length-delimited tuple encoding, including variable-length key transcripts. -/
def frame (a b : List Bool) : List Bool := encPair encBits encBits (a, b)

/-- Number of compressed output entries. Only the bottom row contributes
digits, with two columns per compressed companion. -/
def companions (p : Params) : ℕ :=
  (p.ell + (p.B - 1) * p.r) * (2 * p.tau) * p.tau * 2

/-- The public linear system associated to one queried predicate.
The constraint is retained separately to avoid decoding the bit transcript. -/
structure KeySystem (p : Params) where
  matrix : Fin p.W → Fin p.keyLength → Poly p.n p.q
  target : Fin p.W → Poly p.n p.q

/-- Data shared by the two hint experiments. Inputs have already been
programmed before their digits determine the compressed matrices. -/
structure Program (p : Params) where
  publicView : List Bool
  init : Fin (2 * p.tau) → Poly p.n p.q
  initR : Fin (2 * p.tau) → Fin p.mB → Poly p.n p.q
  compact : Fin (companions p) → Poly p.n p.Q
  compactR : Fin (companions p) → Fin p.mc → Poly p.n p.Q
  maskIndex : Fin (companions p) → ℕ
  system : KeySystem p
  witness : List Bool

/-- Scheme-specific kernels for one fixed admissible query policy. The
programmer includes the helpers, message, and input rows in publicView.
The two key samplers receive the same public view and key width. Only
SamplePre receives the programmed gadget trapdoor witness. Faithfulness
of a chosen instantiation to the scheme is a separate obligation. -/
structure Kernels (p : Params) where
  Z : PMF (Fin (p.ell * (2 * p.tau)) → Fin p.mB → Poly p.n p.q)
  inputBase : Anchor p → Poly p.n p.Q →
    (Fin (p.ell * (2 * p.tau)) → Fin p.mB → Poly p.n p.q) → Inputs p
  program : Anchor p → (Fin p.mB → Poly p.n p.Q) → Poly p.n p.Q →
    (Fin (p.ell * (2 * p.tau)) → Fin p.mB → Poly p.n p.q) → Inputs p → PMF (Program p)
  sampleLeftBlock : ℚ → KeySystem p → List Bool → Trap p → PMF (List Bool)
  samplePre : ℚ → KeySystem p → List Bool → List Bool → PMF (List Bool)

/-- Entrywise rounding modulo q. -/
def down (p : Params) (a : Poly p.n p.Q) : Poly p.n p.q :=
  fun i => ((a i).val + p.p / 2) / p.p |> Nat.cast

inductive World where
  | h1 | h2 | h3
  deriving DecidableEq

/-- H1 uses fresh errors. H2 adds the signed products with the same anchor
residuals across all columns. H3 also replaces TrapGen and SampleLeftBlock.
No simulation norm inflation is added to the supplied practical sigma. -/
def hybrid (x : Instance) (K : Kernels x.p) (w : World) : PMF (List Bool) := do
  let p := x.p
  let _ : NeZero p.Q := ⟨x.positive.ne'⟩
  let (A, T) ← if w = .h3 then
      (PMF.uniformOfFintype (Anchor p)).map fun a => (a, (0 : Trap p))
    else trapGen x
  let s ← sampleMat (ModuleLWE.coeffLaw p.Q (.bounded 1)) 1 p.n
  let e ← sampleMat (noise p.Q p.sigmaChi) p.mB p.n
  let b := fun i => negacyclicMul (s 0) (A 0 i) + A 1 i + e i
  let sq : Poly p.n p.q := fun i => ((s 0 i).valMinAbs : ZMod p.q)
  let eb := fun i => down p (b i) - negacyclicMul sq (down p (A 0 i)) - down p (A 1 i)
  let Z ← K.Z
  let et ← sampleMat (noise p.q p.sigmaFl) (p.ell * (2 * p.tau)) p.n
  let inputs : Inputs p := fun j => K.inputBase A (s 0) Z j + et j -
    if w = .h1 then 0 else ∑ i, negacyclicMul (eb i) (Z j i)
  let D ← K.program A b (s 0) Z inputs
  let ei ← sampleMat (noise p.q p.sigmaFl) (2 * p.tau) p.n
  let ec ← sampleMat (noise p.Q p.sigmaFl) (companions p) p.n
  let init := fun j => D.init j + ei j +
    if w = .h1 then 0 else ∑ i, negacyclicMul (eb i) (D.initR j i)
  let compact := fun j => D.compact j + ec j +
    if w = .h1 then 0 else ∑ i : Fin p.mc,
      negacyclicMul (autCoeffs p.n (D.maskIndex j) ((List.ofFn e)[i.val]?.getD 0))
        (D.compactR j i)
  let view := frame (ModuleLWE.encodeSecret (A 0)) <|
    frame (ModuleLWE.encodeSecret (A 1)) <| frame (ModuleLWE.encodeSecret b) <|
    frame (ModuleLWE.encodeSecret inputs) <| frame D.publicView <|
    frame (ModuleLWE.encodeSecret init) (ModuleLWE.encodeSecret compact)
  let keys ← if w = .h3 then K.samplePre p.sigma D.system view D.witness
    else K.sampleLeftBlock p.sigma D.system view T
  return frame view keys

inductive Relaxation where
  | circularQ | hintCircular | smallSigma
  deriving DecidableEq

structure Schedule (Shape : Type) where
  instanceAt : Shape → ℕ → Instance
  kernels : ∀ θ n, Kernels (instanceAt θ n).p
  strength : Relaxation → Shape → Growth

variable {Shape : Type} (S : Schedule Shape)

def assumptions (r : Relaxation) : Assumption where
  Shape := Shape
  H := S.strength r
  problem θ n :=
    let x := S.instanceAt θ n
    let h := hybrid x (S.kernels θ n)
    match r with
    | .circularQ => .decision (x.circularLaw true) (x.circularLaw false)
    | .hintCircular => .decision (h .h1) (h .h2)
    | .smallSigma => .decision (h .h2) (h .h3)

def PracticalRegistry : Registry := Registry.of (assumptions S)

def PracticalAssumptions : Prop := ∀ r, (assumptions S r).Holds

end
end AdvancedEncryption.ExpLUT.Practical
