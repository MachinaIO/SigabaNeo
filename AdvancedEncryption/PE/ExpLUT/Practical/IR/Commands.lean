import PE.ExpLUT.Practical.IR.Events

/-! The typed sampler program has the exact column result, including rejection on the supplied tape. -/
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

open SpectralSampler
variable {P : Profile p}

def Wires (a : Arithmetic P) : Port → Type
  | .trap => Input p
  | .spectrum => a.Spectrum
  | .matrix => a.Spectrum × a.Matrix
  | .factor => a.Spectrum × a.Factors
  | .white => (a.Spectrum × a.Factors) × Seeds P
  | .colored => a.Colored
  | .centers => Coordinate p → ℤ
  | .perturbed | .output => Column p
  | .syndrome => Column p × R p
  | .digits => Column p × R p × Draws p

def command (a : Arithmetic P) (D : Tables p) (I : Input p) (w : List Bool) :
    Runner Kernel (Wires a)
  | _,_,.forwardTrap,t => some (a.transform t)
  | _,_,.gram,t => some (t,a.gram t)
  | _,_,.eliminate,x => some (x.1,a.eliminate x.2)
  | _,_,.sampleWhite,x =>
    ((seeds P D).read ((w.take (budget P D)).take (seeds P D).size)).map (x,·)
  | _,_,.applyFactor,x => some (a.color x.1.1 x.1.2 x.2)
  | _,_,.inverse,x => some (a.inverse x)
  | _,_,.round,x => (rounding D x).read ((w.take (budget P D)).drop (seeds P D).size)
  | _,_,.residual,y => some (y,syndrome I y)
  | _,_,.sampleG,x =>
    (events D x.2 (GPV.schedule p) ⟨0,0⟩ (w.drop (budget P D))).map fun z => (x.1,x.2,z)
  | _,_,.finish,x => some (x.1 + stack I.T (finish P.ok x.2.1 x.2.2))

def execute (a : Arithmetic P) (D : Tables p) (I : Input p) (w : List Bool) :=
  Micro.column.run (V:=Wires a) (L:=Kernel) (command a D I w) I

private theorem lift_result {α β : Type} (x : Option α) (f : α → β) :
    (x.bind fun z => some (f z)) = x.map f := by cases x <;> rfl

theorem execute_eq (a : Arithmetic P) (D : Tables p) (I : Input p) (w : List Bool) :
    execute a D I w = produce P D I (centersOf a I) w := by
  simp only [execute,Micro.column,prepare,Micro.draw,Chain.append,Chain.run,command,produce,
    Wires,Option.bind_some,Option.bind_map,Function.comp_def,lift_result,Option.map_map]
  rfl

theorem execute_dense (P : Profile p) (D : Tables p) (I : Input p) (w : List Bool) :
    execute (dense P) D I w = (FiniteSampler.column I P D).read w := by
  rw [execute_eq,dense_eq,direct_produce]

theorem execute_fast (P : Profile p) (D : Tables p) (I : Input p) (d : ℕ) (w : List Bool) :
    execute (fast P d) D I w = (FastTransform.rawColumn d I P D).read w := by
  rw [execute_eq,fast_eq,fast_produce]
end Sampler

end
end AdvancedEncryption.ExpLUT.Practical.IR
