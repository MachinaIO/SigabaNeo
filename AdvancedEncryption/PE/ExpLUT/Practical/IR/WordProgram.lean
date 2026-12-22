import PE.ExpLUT.Practical.IR.WordCenters
import PE.ExpLUT.Practical.IR.Lowering

/-! PEIR word interpreter for the online command chain, including the single publication check. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Word
open _root_.ExpLUT.LDL

open ExpLUTIR.Micro SpectralSampler
variable {P : Profile p} {I : Input p} {d : ℕ} {u : Output}


def Ports (p : Params) : Port → Type
  | .trap | .spectrum | .matrix => Empty
  | .factor => Output
  | .white => Online
  | .colored => Online × Buffer
  | .centers => Coordinate p → ℤ
  | .perturbed | .output => Column p
  | .syndrome => Column p × R p
  | .digits => Column p × R p × Draws p

def applyBuffer (g : Online) : Option (Online × Buffer) :=
  let a := value g.applyAll
  if a.ok then some (g,a.matrix) else none

def readBack (p : Params) (pair : Online × Buffer) :=
  let g := pair.1
  (value (collectCenters (g.inverseAt pair.2) (g.width*g.length))).map (unpack p)

theorem apply_read (P : Profile p) (u : Output) (x : Seeds P) :
    (applyBuffer (device u P x)).bind (readBack p) = execute P u x := by
  rw [execute,Online.centers,value_seq,applyBuffer]
  split <;> rfl

/-- The factor port is the only entry to the online suffix. It is
impossible to fabricate a trap, spectrum or Gram matrix in this runner. -/
def op (P : Profile p) (D : Tables p) (I : Input p) (w : List Bool) :
    Runner Kernel (Ports p)
  | _,_,.forwardTrap,t => nomatch t
  | _,_,.gram,t => nomatch t
  | _,_,.eliminate,t => nomatch t
  | _,_,.sampleWhite,b =>
    ((Sampler.seeds P D).read ((w.take (Sampler.budget P D)).take
      (Sampler.seeds P D).size)).map (device b P)
  | _,_,.applyFactor,x => applyBuffer x
  | _,_,.inverse,x => readBack p x
  | _,_,.round,x => (Sampler.rounding D x).read
      ((w.take (Sampler.budget P D)).drop (Sampler.seeds P D).size)
  | _,_,.residual,y => some (y,syndrome I y)
  | _,_,.sampleG,x =>
    (Sampler.events D x.2 (GPV.schedule p) ⟨0,0⟩ (w.drop (Sampler.budget P D))).map
      fun z => (x.1,x.2,z)
  | _,_,.finish,x => some (x.1 + stack I.T (finish P.ok x.2.1 x.2.2))

def online (P : Profile p) (D : Tables p) (u : Output) (I : Input p) (w : List Bool) :=
  Micro.draw.run (V:=Ports p) (L:=Kernel) (op P D I w) u

def prefixProgram : Chain Kernel .factor .centers :=
  .step .sampleWhite (.step .applyFactor (.step .inverse .stop))
def suffixProgram : Chain Kernel .centers .output :=
  .step .round (.step .residual (.step .sampleG (.step .finish .stop)))

theorem split : Micro.draw = prefixProgram.append suffixProgram := rfl

theorem retain {α : Type} (a : Option α) : (a.bind fun x => some x) = a := by
  cases a <;> rfl

theorem front (P : Profile p) (D : Tables p) (u : Output) (I : Input p) (w : List Bool) :
    prefixProgram.run (V:=Ports p) (L:=Kernel) (op P D I w) u =
      ((Sampler.seeds P D).read ((w.take (Sampler.budget P D)).take
        (Sampler.seeds P D).size)).bind (execute P u) := by
  simp only [prefixProgram,Chain.run,op,Ports,retain,Option.bind_map,Function.comp_def]
  exact congrArg (Option.bind _) (funext (apply_read P u))

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
