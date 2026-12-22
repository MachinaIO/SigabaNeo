import PE.ExpLUT.Practical.CircuitUniformCovariance

/-! A single parameter transducer for arbitrary ring sizes, public
primes, gadget bases, rational scales and register widths. The width
parameters, dimension, digit count and half-angle count are unary. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.RationalTape
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Turing.MultiTapeTM ComputableTidilyInPolyTime
open Tables Binary
open Calibrated (Request Setting realPins scalePins choiceCount matrix spread)
open PreimageSampling FixedPoint
open Param (bits Rotation)
variable {A : Type} {E : A ↪ List Bool}

abbrev Layout := (ℕ × ℕ × ℕ × List ℕ) × Ratio × ℕ × ℕ
abbrev encLayout := encPair (encPair encUnary (encPair encUnary (encPair encNat (encList encNat))))
  (encPair encRatio (encPair encUnary encUnary))

abbrev Choices := (Ratio × Ratio) × ℕ × Binary.Triple
abbrev encChoices := encPair (encPair encRatio encRatio) (encPair encUnary encTriple)

def describe (p : Params) (b k : ℕ) : Layout :=
  ((p.n,p.digitsPerLimb,p.betaG,p.qPrimes),pair p.sigma,b,k)

def constants (g r : ℚ) (j : ℕ) (a : Extension.Profile) : Choices :=
  ((pair g,pair r),j,triple a)

def render (u : Layout) (x : Choices) :=
  let b := u.2.2.1
  registers u.2.2.2 x.2.2 ++ build u.1.1 x.2.1 b ++ cov b u.2.1 x.1.1 x.1.2 ++
    record b (q64 x.1.2).toNat ++
    grid u.1.1 b u.1.2.1 u.1.2.2.1 u.1.2.2.2 (q64 x.1.1).toNat

theorem pad_pt {k x : A → ℕ} (hk : Unary E k) (hx : Bin E x) :
    ComputableTidilyInPolyTime (fun t => field (k t) (x t)) E encBits :=
  mapBits (f := fun a i => (x a).testBit i) hk (binary_testBit (hx.comp (fst _ _)) (snd _ _))

theorem params_pt {k : A → ℕ} {x : A → Binary.Triple}
    (hk : Unary E k) (hx : ComputableTidilyInPolyTime x E encTriple) :
    ComputableTidilyInPolyTime (fun a => registers (k a) (x a)) E encBits := by
  have f := (fst _ _).comp hx
  have m : Bin E (fun a => min (x a).1 (2^129)) := by
    simp only [min_def]
    exact ite_decide (binary_le' f (const _)) f (const _)
  have l : Unary E (fun a => Adjustable.len (k a)) := by unfold Unary Adjustable.len at *; fun_prop
  exact bitsAppend (field_pt _ m) (bitsAppend (pad_pt l ((fst _ _).comp ((snd _ _).comp hx)))
    (pad_pt l ((snd _ _).comp ((snd _ _).comp hx))))

theorem render_pt {u : A → Layout} {x : A → Choices}
    (hu : ComputableTidilyInPolyTime u E encLayout) (hx : ComputableTidilyInPolyTime x E encChoices) :
    ComputableTidilyInPolyTime (fun a => render (u a) (x a)) E encBits := by
  have base := (fst _ _).comp hu
  have b := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hu))
  have k := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp hu))
  have n := (fst _ _).comp base
  have s := (fst _ _).comp ((snd _ _).comp hu)
  have g := (fst _ _).comp ((fst _ _).comp hx)
  have r := (snd _ _).comp ((fst _ _).comp hx)
  have t := (fst _ _).comp ((snd _ _).comp hx)
  have v := (snd _ _).comp ((snd _ _).comp hx)
  have a := (snd _ _).comp base
  have c := (snd _ _).comp a
  exact bitsAppend (bitsAppend (bitsAppend (bitsAppend (params_pt k v) (build_pt n t b))
    (cov_pt b s g r)) (record_pt b (sigma_pt r))) (grid_pt n b ((fst _ _).comp a)
      ((fst _ _).comp c) ((snd _ _).comp c) (sigma_pt g))

theorem render_machine : Batch.Timed (encPair encLayout encChoices)
    (fun v : Layout × Choices => render v.1 v.2) :=
  Batch.timed (render_pt (fst _ _) (snd _ _))

end ExpLUTSaved.Uniform.RationalTape
