import PE.ExpLUT.Practical.CircuitUniformKeyIndexed

/-! Compute the actual working precision from the public integer data.
The proof connects this computation to the established worst-case pivot
bound on every decoded input, including invalid trapdoors. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace KeyNet
open SpectralSampler PreimageSampling BlockSampler
open ExpLUTSaved.KeyNet (Static Limits WideEnough raw raw_decode height assembled
  profileBits publicWidth constantsWidth rootsWidth shiftWidth gpvWidth Roots)
variable {p : Params} {f : BlockSampler.Factors}

def Data.coeffBits (d : Data p) :=
  [d.baseQ,d.alphaQ,d.crossQ,d.bottomQ].toFinset.sup fun z => z.natAbs.size

def Data.rotBits (d : Data p) := Finset.univ.sup fun j => Finset.univ.sup fun i =>
  max (d.roots j i).1.natAbs.size (d.roots j i).2.natAbs.size

def Data.scaleBits (d : Data p) :=
  CDT.shift (Noise.params ⟨p.sigma,fun _ => 0,some p.keyCutoff⟩) +
  CDT.shift ⟨0,d.roundSigma,fun _ => 0⟩ +
  Finset.univ.sup fun e => CDT.shift ⟨0,d.digitSigma e,fun _ => 0⟩

def Data.bits (d : Data p) :=
  65+SetupNet.small p+(2*d.seedCut+1).size+d.coeffBits+d.rotBits+d.scaleBits+gpvWidth p

def Data.precision (d : Data p) :=
  d.bits + 3^p.mBar*(matWidth p d.bits+65)

variable {d : Data p} {P : Profile p}
theorem Matches.roots (v : Matches d P) : Roots P :=
  fun j i => ⟨⟨_,v.re j i⟩,⟨_,v.im j i⟩⟩

theorem Matches.coeffBits (v : Matches d P) : d.coeffBits = constantsWidth P := by
  apply le_antisymm
  · apply Finset.sup_le
    intro z hz
    have e : FixedPoint.decode 64 z ∈ [SpectralSampler.base P,SpectralSampler.alpha P,SpectralSampler.cross P,bottomRoot P] := by
      simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl <;> simp [v.base,v.alpha,v.cross,v.bottom]
    rw [←raw_decode z]
    unfold constantsWidth
    apply Finset.le_sup (f := fun x => (raw x).natAbs.size)
    exact List.mem_toFinset.mpr e
  · apply Finset.sup_le
    intro x hx
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hx
    have e : raw x ∈ [d.baseQ,d.alphaQ,d.crossQ,d.bottomQ] := by
      rcases hx with rfl|rfl|rfl|rfl <;>
        simp [←v.base,←v.alpha,←v.cross,←v.bottom,raw_decode]
    exact Finset.le_sup (f := fun z => z.natAbs.size) (List.mem_toFinset.mpr e)

theorem Matches.bits (v : Matches d P) : d.bits = profileBits P := by
  have r : d.rotBits = rootsWidth P := by
    simp only [Data.rotBits,rootsWidth,height,←v.re,←v.im,raw_decode]
  have s : d.scaleBits = shiftWidth P := by
    simp only [Data.scaleBits,shiftWidth,v.rounding,v.digit]
  rw [Data.bits,v.coeffBits,r,s,v.seed]
  rfl

theorem Matches.precision (v : Matches d P) : d.precision = publicWidth P := by
  rw [Data.precision,v.bits]
  rfl

variable {J : InputData p}
theorem widths (h : FinitePE.Fits p) (z : Initialized J.profile f) :
    Limits J.profile J.data.precision ∧ WideEnough p J.data.precision := by
  rw [J.cert.precision]
  exact ExpLUTSaved.KeyNet.publicWidths h z J.cert.roots

end KeyNet
end ExpLUTSaved.Uniform
