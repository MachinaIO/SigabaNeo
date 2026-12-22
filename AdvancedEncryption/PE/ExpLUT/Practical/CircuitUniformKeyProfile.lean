import PE.ExpLUT.Practical.CircuitUniformPivotWidth

/-! Public Q64 parameters. The ideal PMF, roots in ℂ and all other mathematical
fields of the specification are erased. The generator reads integer roots,
four signed coefficients, two sorts of sampling widths and the seed cutoff. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace KeyNet
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet
open FixedPoint SpectralSampler PreimageSampling
open ExpLUTSaved.KeyNet (Static Limits WideEnough raw raw_decode height assembled)
variable {p : Params} {k : ℕ} {S : Type} {G : Ctx S}

structure Data (p : Params) where
  roots : Fin p.n → Fin p.n → ℤ × ℤ
  baseQ : ℤ
  alphaQ : ℤ
  crossQ : ℤ
  bottomQ : ℤ
  seedCut : ℕ
  roundSigma : ℕ
  digitSigma : GPV.Event p → ℕ

structure Matches (d : Data p) (P : Profile p) : Prop where
  re : ∀ j i, decode 64 (d.roots j i).1 = (P.roots j i).re
  im : ∀ j i, decode 64 (d.roots j i).2 = (P.roots j i).im
  base : decode 64 d.baseQ = base P
  alpha : decode 64 d.alphaQ = alpha P
  cross : decode 64 d.crossQ = cross P
  bottom : decode 64 d.bottomQ = bottomRoot P
  seed : d.seedCut = P.seedCut
  rounding : d.roundSigma = ⌊(P.roundingStd : ℝ)*BlockSampler.IntegerTable.unit⌋₊
  digit : ∀ e, d.digitSigma e = BlockSampler.gadgetSigma P e

structure InputData (p : Params) where
  data : Data p
  spec : Erased (Profile p)
  valid : Matches data spec.out
  threshold : ℕ
  exceptions : ℕ
  covers : Precision.Condition spec.out threshold exceptions

variable (J : InputData p)
noncomputable def InputData.profile : Profile p :=
  { J.spec.out with seedCut := J.data.seedCut }

theorem InputData.eq : J.profile = J.spec.out := by
  unfold InputData.profile
  rw [J.valid.seed]

theorem InputData.admissible : Precision.Condition J.profile J.threshold J.exceptions := by
  rw [J.eq]
  exact J.covers

def InputData.tighten (h b : ℕ) (e : Precision.Condition J.profile h b) : InputData p :=
  {J with threshold := h, exceptions := b, covers := by rw [←J.eq]; exact e}

theorem InputData.cert : Matches J.data J.profile := J.eq.symm ▸ J.valid

@[macro_inline] def rStatic {x : ℝ} {z : ℤ} (g : decode 64 z = x)
    (l : (raw x).natAbs.size ≤ k) : RealW k G (fun _ => x) := by
  rw [←g,raw_decode] at l
  exact ⟨_,iconst z (Nat.size_le.mp l),fun _ => g⟩

def rotNet (L : Static J.profile k) (j i : Fin p.n) : C k G (fun _ => J.profile.roots j i) :=
  ⟨rStatic (J.cert.re j i) (max_le_iff.mp (L.rot j i)).1,
    rStatic (J.cert.im j i) (max_le_iff.mp (L.rot j i)).2⟩

end KeyNet
end ExpLUTSaved.Uniform
