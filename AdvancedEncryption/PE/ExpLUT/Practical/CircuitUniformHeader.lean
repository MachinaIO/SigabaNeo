import PE.ExpLUT.Practical.CircuitUniformFactorBody
import PE.ExpLUT.Practical.CircuitUniformExpansion

/-! A signed spectral table, the initialized preimage factors, and the
independent classical noise factors. All three are physical inputs. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Variable
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet
open FixedPoint SpectralSampler PreimageSampling
open ExpLUTSaved.KeyNet (Static Limits WideEnough raw raw_decode height assembled)
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {p : Params} {J : InputData p}
variable {S : Type} {G H : Ctx S} {k m n u v : ℕ}

open Param (Rotation Spectrum rootW init pins parse coins bits body body_correct install FrameP Pins)

structure Header (J : InputData p) where
  rot : Rotation J
  f : BlockSampler.Factors
  z : BlockSampler.Initialized J.profile f
  g : BlockSampler.Factors

namespace Header
def wire : Pins (Header J) (Rotation.count J + (70*64 + 70*64)) :=
  fun d => Fin.addCases (Rotation.wire d.rot) (Fin.addCases (bankPins d.f) (bankPins d.g))

private theorem split {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) :
    List.ofFn (fun i => Fin.addCases (motive := fun _ => Bool) x y i) = List.ofFn x ++ List.ofFn y := by
  rw [List.ofFn_add]
  change List.ofFn (fun i => Fin.addCases (motive := fun _ => Bool) x y (Fin.castAdd n i)) ++ _ = _
  simp only [Fin.addCases_left,Fin.addCases_right]

private theorem split3 {m n k : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) (z : Fin k → Bool) :
    List.ofFn (fun i => Fin.addCases (motive := fun _ => Bool) x (Fin.addCases y z) i) =
      List.ofFn x ++ (List.ofFn y ++ List.ofFn z) := by
  rw [split]
  exact congrArg (fun r => List.ofFn x ++ r) (split y z)

theorem flat (d : Header J) : bits wire d =
    bits Rotation.wire d.rot ++ (bits bankPins d.f ++ bits bankPins d.g) := by
  exact split3 (Rotation.wire d.rot) (bankPins d.f) (bankPins d.g)

def roots (J : InputData p) (m n : ℕ) :
    Spectrum J.data.precision (init m n wire) (fun t : FrameP (Header J) m n => t.1.rot) := by
  apply rootW (Nat.le_add_right _ _)
  intro i
  simpa only [wire,Fin.addCases_left] using
    pins (m := m) (n := n) (wire (J := J)) (Fin.castAdd (70*64+70*64) i)

def first (J : InputData p) (m n : ℕ) :
    Bank (init m n wire) (fun t : FrameP (Header J) m n => t.1.f) := by
  apply readBank
  intro i
  simpa only [wire,Fin.addCases_right,Fin.addCases_left] using
    pins (m := m) (n := n) (wire (J := J)) (Fin.natAdd (Rotation.count J) (Fin.castAdd (70*64) i))

def second (J : InputData p) (m n : ℕ) :
    Bank (init m n wire) (fun t : FrameP (Header J) m n => t.1.g) := by
  apply readBank
  intro i
  simpa only [wire,Fin.addCases_right] using
    pins (m := m) (n := n) (wire (J := J)) (Fin.natAdd (Rotation.count J) (Fin.natAdd (70*64) i))

end Header
end ExpLUTSaved.Uniform.Variable
