import PE.ExpLUT.Practical.CircuitUniformCapacity

/-! Binary seed cutoff and rational scales suffice for register sizing.
The structural counts are unary, the prime list and radix are binary. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace RationalTape.Auto
open Turing.MultiTapeTM ComputableTidilyInPolyTime
open Tables
open PreimageSampling FixedPoint
open ExpLUTSaved.KeyNet (gpvWidth)
open ExpLUTSaved.CDT (U)
variable {A : Type} {E : A ↪ List Bool}
variable {p : Params} {n b d i j s : A → ℕ} {q : A → List ℕ}

open Binary (sqrt_pt div_pt mul_pt)
variable {g r σ : A → Ratio}
  (hs : ComputableTidilyInPolyTime σ E encRatio)
  (hg : ComputableTidilyInPolyTime g E encRatio)
  (hr : ComputableTidilyInPolyTime r E encRatio)

abbrev Draft := (ℕ × ℕ × ℕ × List ℕ) × Ratio × ℕ
abbrev encDraft := encPair (encPair encUnary (encPair encUnary (encPair encNat (encList encNat))))
  (encPair encRatio encNat)

def draft (p : Params) (m : ℕ) : Draft :=
  ((p.n,p.digitsPerLimb,p.betaG,p.qPrimes),pair p.sigma,m)

def layout (q : Draft) (x : Choices) : Layout :=
  (q.1,q.2.1,size q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1 x.1.1 x.1.2 q.2.2,
    max x.2.2.2.1.size x.2.2.2.2.size)

variable {u : A → Draft} {x : A → Choices}
theorem layout_pt (a : ComputableTidilyInPolyTime u E encDraft)
    (b : ComputableTidilyInPolyTime x E encChoices) :
    ComputableTidilyInPolyTime (fun z => layout (u z) (x z)) E encLayout := by
  have q := a.fst'.snd'
  have j := capacity_pt a.snd'.fst' b.fst'.fst' b.fst'.snd' q.fst' q.snd'.fst' q.snd'.snd' a.snd'.snd'
  have t := b.snd'.snd'.snd'
  exact prod a.fst' (prod a.snd'.fst' (prod j
    (unary_max.comp (prod (size_pt t.fst') (size_pt t.snd')))))

theorem layout_eq (h : FinitePE.Fits p) (m i : ℕ) (g r : ℚ) (a : Extension.Profile) :
    layout (draft p m) (constants g r i a) =
      describe p (Tables.data p i g r m).bits (max a.step.size a.cutoff.size) := by
  simp only [layout,draft,constants,describe,Binary.triple,size_eq h i]

def control (x : Draft × Choices) :=
  let y := layout x.1 x.2
  (y.2.2,render y x.2)

abbrev encControl := encPair (encPair encUnary encUnary) encBits
theorem control_pt : ComputableTidilyInPolyTime control (encPair encDraft encChoices) encControl := by
  have u := layout_pt (fst encDraft encChoices) (snd _ _)
  exact prod u.snd'.snd' (render_pt u (snd _ _))

theorem control_machine : Batch.Timed (encPair encDraft encChoices)
    (fun x => encControl (control x)) :=
  Batch.timed ((show ComputableTidilyInPolyTime (fun z => encControl z) encControl encBits
    from of_eq (fun _ => rfl)).comp control_pt)

theorem control_eq {J : KeyNet.InputData p} {i k m : ℕ} {g r : ℚ}
    (h : FinitePE.Fits p) (d : Calibrated.Request J k)
    (a : d.r.source.data = Tables.data p i g r m)
    (l : d.r.source.data.bits = J.data.bits)
    (b : max d.spec.a.step.size d.spec.a.cutoff.size = k) :
    control (draft p m,constants g r i d.spec.a) =
      ((J.data.bits,k),Calibrated.prefixBits d) := by
  simp only [control,layout_eq h,←a,l,b,render_eq d a]
  rfl

end RationalTape.Auto
end ExpLUTSaved.Uniform
