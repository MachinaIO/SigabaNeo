import PE.ExpLUT.Practical.CircuitUniformScaleBranch

/-! A common precision and seed modulus suffice. Every other spectral
input can vary: roots, four covariance coefficients, rounding width,
all digit widths and the two multiplier banks. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.KeyNet
variable {p : Params} {J : InputData p} {f : BlockSampler.Factors}

def InputData.working (J : InputData p) :=
  Precision.precision p J.data.bits J.threshold J.exceptions

theorem calibratedWidths (h : FinitePE.Fits p) (z : BlockSampler.Initialized J.profile f) :
    ExpLUTSaved.KeyNet.Limits J.profile J.working ∧ ExpLUTSaved.KeyNet.WideEnough p J.working :=
  Precision.limits h z J.cert.roots J.cert.bits.ge J.admissible

end ExpLUTSaved.Uniform.KeyNet
namespace ExpLUTSaved.Uniform.Calibrated
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet
open FixedPoint SpectralSampler PreimageSampling
open ExpLUTSaved.KeyNet (Static Limits WideEnough raw raw_decode height assembled)
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {p : Params} {J : InputData p}
variable {S : Type} {G H : Ctx S} {k m n u v : ℕ}

open ExpLUTSaved.KeyNet (staticEnough publicPeak profileBits)
open BlockSampler (Initialized)

structure Setting (J : InputData p) where
  source : InputData p
  cap : source.data.bits ≤ J.data.bits
  seed : source.data.seedCut = J.data.seedCut
  bank : BlockSampler.Factors
  valid : Initialized source.profile bank
  safe : Precision.Condition source.profile J.threshold J.exceptions

namespace Setting
variable (r : Setting J)
def pack : InputData p :=
  ⟨{r.source.data with seedCut := J.data.seedCut},r.source.spec,by rw [←r.seed]; exact r.source.valid,
    r.source.threshold,r.source.exceptions,r.source.covers⟩

noncomputable def profile := r.pack.profile
theorem pack_eq : r.pack = r.source := by
  unfold pack
  simp only [←r.seed]

theorem z : Initialized r.profile r.bank := by
  rw [profile,pack_eq]
  exact r.valid

theorem fits : profileBits r.profile ≤ J.data.bits := by
  rw [profile,pack_eq,←r.source.cert.bits]
  exact r.cap

theorem static : Static r.profile J.data.bits :=
  staticEnough r.z r.pack.cert.roots r.fits

theorem limits (h : FinitePE.Fits p) : Limits r.profile J.working := by
  have a : Precision.Condition r.profile J.threshold J.exceptions := by
    rw [profile,pack_eq]
    exact r.safe
  exact (Precision.limits h r.z r.pack.cert.roots r.fits a).1

def round : CDT.Params := ⟨0,r.pack.data.roundSigma,r.bank⟩
def digit (e : GPV.Event p) : CDT.Params := ⟨0,r.pack.data.digitSigma e,r.bank⟩

theorem round_eq :
    r.round = ⟨0,⌊(r.profile.roundingStd : ℝ)*BlockSampler.IntegerTable.unit⌋₊,r.bank⟩ := by
  unfold round profile
  rw [r.pack.cert.rounding]

theorem digit_eq (e : GPV.Event p) :
    r.digit e = ⟨0,BlockSampler.gadgetSigma r.profile e,r.bank⟩ := by
  unfold digit profile
  rw [r.pack.cert.digit]

theorem round_bound : CDT.shift r.round ≤ J.data.bits := by
  rw [r.round_eq]
  exact r.static.rounding

theorem digit_bound (e : GPV.Event p) : CDT.shift (r.digit e) ≤ J.data.bits := by
  rw [r.digit_eq]
  exact r.static.digit e
end Setting

structure Wires (k : ℕ) (G : Ctx S) (R : S → Setting J) where
  root : ∀ j i, C k G (fun t => (R t).profile.roots j i)
  base : RealW k G (fun t => SpectralSampler.base (R t).profile)
  alpha : RealW k G (fun t => SpectralSampler.alpha (R t).profile)
  cross : RealW k G (fun t => SpectralSampler.cross (R t).profile)
  bottom : RealW k G (fun t => SpectralSampler.bottomRoot (R t).profile)
  bank : Variable.Bank G (fun t => (R t).bank)
  round : Control J.data.bits G (fun t => (R t).round)
  digit : ∀ e, Control J.data.bits G (fun t => (R t).digit e)
  le : J.data.bits ≤ k

def Wires.inc {R : S → Setting J} (d : Wires k G R) (e : G ≼ₛ H) : Wires k H R :=
  ⟨fun j i => sc e (d.root j i),sr e d.base,sr e d.alpha,sr e d.cross,sr e d.bottom,
    d.bank.inc e,d.round.inc e,fun i => (d.digit i).inc e,d.le⟩
end ExpLUTSaved.Uniform.Calibrated
