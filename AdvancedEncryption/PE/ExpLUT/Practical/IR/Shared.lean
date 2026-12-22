import PE.ExpLUT.Practical.IR.Commands

/-! Trapdoor-indexed preparation with exact reuse across requests and retries. -/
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

/-- A plan is specialized at parameter time. The spectrum cannot
depend on per-request targets or fresh randomness. -/
structure Plan (P : Profile p) extends Arithmetic P where
  common : ∀ I J : Input p, I.T = J.T → transform I = transform J

def directPlan (P : Profile p) : Plan P where
  toArithmetic := dense P
  common I J eq := by
    change SpectralSampler.block I P = SpectralSampler.block J P
    funext j k b
    rw [SpectralSampler.block,SpectralSampler.block,eq]

def fastPlan (P : Profile p) (d : ℕ) : Plan P where
  toArithmetic := fast P d
  common I J eq := by
    change spectra d I = spectra d J
    funext j k b
    rw [spectra,spectra,eq]

abbrev Prepared (a : Plan P) := Wires a.toArithmetic .factor

def cache (a : Plan P) (T : Trap p) : Prepared a :=
  let t := a.transform ⟨0,T,0⟩
  (t,a.eliminate (a.gram t))

theorem cached (a : Plan P) (D : Tables p) (I : Input p) (w : List Bool) :
    prepare.run (V:=Wires a.toArithmetic) (L:=Kernel)
      (command a.toArithmetic D I w) I = some (cache a I.T) := by
  simp only [prepare,Chain.run,command,Wires,Option.bind_some,cache]
  rw [a.common I ⟨0,I.T,0⟩ rfl]
  rfl

def online (a : Plan P) (D : Tables p) (b : Prepared a) (I : Input p)
    (w : List Bool) : Option (Column p) :=
  Micro.draw.run (V:=Wires a.toArithmetic) (L:=Kernel)
    (command a.toArithmetic D I w) b

theorem share (a : Plan P) (D : Tables p) (I : Input p) (w : List Bool) :
    online a D (cache a I.T) I w = execute a.toArithmetic D I w := by
  have h := Chain.composition (V:=Wires a.toArithmetic) (L:=Kernel)
    (command a.toArithmetic D I w) prepare Micro.draw I
  rw [cached,Option.bind_some] at h
  exact h.symm
end Sampler

end
end AdvancedEncryption.ExpLUT.Practical.IR
