import PE.ExpLUT.Practical.IR.Factor

/-! Specialization of the actual trap spectrum, covariance, LDL and coloring instructions in the two arithmetic models. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Sampler
open ExpLUTIR.Micro

open FastTransform SpectralSampler
open scoped ComplexConjugate

/-- The arithmetic implementation selects the types held at four
intermediate ports. The instruction sequence is independent of the
choice of dense or radix-two transforms. -/
structure Arithmetic (P : Profile p) where
  Spectrum : Type
  Matrix : Type
  Factors : Type
  Colored : Type
  transform : Input p → Spectrum
  gram : Spectrum → Matrix
  eliminate : Matrix → Factors
  color : Spectrum → Factors → Seeds P → Colored
  inverse : Colored → Coordinate p → ℤ

variable {P : Profile p}

def centersOf (a : Arithmetic P) (I : Input p) (x : Seeds P) : Coordinate p → ℤ :=
  let t := a.transform I
  a.inverse (a.color t (a.eliminate (a.gram t)) x)

def dense (P : Profile p) : Arithmetic P where
  Spectrum := Fin p.n → Fin p.tau → LDL.Vec p.mBar
  Matrix := Fin p.n → LDL.Mat p.mBar
  Factors := Fin p.n → LDL.Factors p.mBar
  Colored := SpectralSampler.Row p → Fin p.n → ℂ
  transform I := block I P
  gram t j := LDL.assemble (bits P) (base P) (alpha P) (t j)
  eliminate A j := direct (bits P) (factor p.mBar) (A j)
  color t F x i j :=
    let mul := LDL.times (bits P)
    match i with
    | .inr k => LDL.roundC (bits P) (white P x (.inr k) j * bottomRoot P)
    | .inl a =>
      let w := ∑ k, mul (t j k a) (white P x (.inr k) j)
      LDL.roundC (bits P) (w * cross P) + ∑ k,
        mul (LDL.scaled (bits P) ((F j).D k) ((F j).L k a)) (white P x (.inl k) j)
  inverse y i :=
    let a := ∑ j, LDL.times (bits P) (conj (P.roots j i.2)) (y i.1 j)
    FixedPoint.trunc (a.re / p.n * 2 ^ bits P)

theorem dense_eq (I : Input p) (P : Profile p) : centersOf (dense P) I = centers I P := by
  funext x i
  simp only [centersOf,dense,direct_eq]
  rfl

abbrev TrapGrid (p : Params) := Fin p.n → Fin p.tau → IntegerLDL.Vec p.mBar

def spectra (d : ℕ) (I : Input p) : TrapGrid p := fun j k a =>
  forward d (fun i => ⟨(I.T a k i).valMinAbs * rawOne,0⟩) j

def hermitian (P : Profile p) (t : TrapGrid p) (j : Fin p.n) : IntegerLDL.Mat p.mBar :=
  let cell (a b : Fin p.mBar) :=
    let v := sumC Finset.univ (fun k => cmul (t j k a) (IntegerLDL.adj (t j k b)))
    IntegerLDL.sub ⟨if a = b then rawBase P else 0,0⟩ (scaleC v (rawAlpha P))
  fun a b => if a = b then ⟨(cell a b).re,0⟩ else
    if b < a then cell a b else IntegerLDL.adj (cell b a)

def fast (P : Profile p) (d : ℕ) : Arithmetic P where
  Spectrum := TrapGrid p
  Matrix := Fin p.n → IntegerLDL.Mat p.mBar
  Factors := Fin p.n → IntegerLDL.Factors p.mBar
  Colored := SpectralSampler.Row p → Fin p.n → WordC
  transform := spectra d
  gram := hermitian P
  eliminate A j := eliminate 64 (factor p.mBar) (A j)
  color t F x i j :=
    let w (a : SpectralSampler.Row p) :=
      forward (n:=p.n) d (fun l => whiteWord (x (index a l)).valMinAbs)
    match i with
    | .inr k => scaleC (w (.inr k) j) (rawBottom P)
    | .inl a =>
      let v := sumC Finset.univ fun k => cmul (t j k a) (w (.inr k) j)
      plusC (scaleC v (rawCross P)) (sumC (Finset.univ.filter (fun k => k ≤ a)) fun k =>
        cmul (IntegerLDL.scaled 64 (F j) k a) (w (.inl k) j))
  inverse y i := (inverse d (y i.1) i.2).re

theorem grid_eq (I : Input p) (d : ℕ) : spectra d I = rawTrap d I.T := by
  funext j k a
  rw [spectra,forward_eq]
  rfl

theorem fast_eq (I : Input p) (P : Profile p) (d : ℕ) :
    centersOf (fast P d) I = rawCenters d I P := by
  funext x i
  simp only [centersOf,fast,eliminate_eq,inverse_eq,forward_eq,grid_eq]
  rfl

theorem fast_factors (I : Input p) (P : Profile p) (d : ℕ) (j : Fin p.n) :
    ((fast P d).eliminate ((fast P d).gram ((fast P d).transform I)) :
      Fin p.n → IntegerLDL.Factors p.mBar) j = rawLDL d I P j := by
  simp only [fast,eliminate_eq,grid_eq]
  rfl
end Sampler

end
end AdvancedEncryption.ExpLUT.Practical.IR
