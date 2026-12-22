import PE.ExpLUT.Practical.CircuitUniformDigitGrid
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

def signed (b : ℕ) (x : ℤ) := field b x.toNat ++ field b (-x).toNat

theorem signed_eq (b : ℕ) (x : ℤ) : signed b x = bits (realPins b) x := by
  have a (v : ℕ) : field b v = List.ofFn (fun i : Fin b => v.testBit i.val) := by
    apply List.ext_getElem
    · simp [field]
    intro i h l
    simp only [field,List.getElem_map,List.getElem_range,List.getElem_ofFn]
  have h (y z : Fin b → Bool) :
      List.ofFn (fun i => Fin.addCases (motive := fun _ => Bool) y z i) =
        List.ofFn y ++ List.ofFn z := by
    rw [List.ofFn_add]
    change List.ofFn (fun i => Fin.addCases (motive := fun _ => Bool) y z (Fin.castAdd b i)) ++ _ = _
    simp only [Fin.addCases_left,Fin.addCases_right]
  simp only [signed,a]
  exact (h _ _).symm

variable {b : A → ℕ} {x : A → ℤ}
theorem signed_pt (hb : Unary E b) (hx : ComputableTidilyInPolyTime x E encIntBin) :
    ComputableTidilyInPolyTime (fun a => signed (b a) (x a)) E encBits := by
  have w (y : A → ℕ) (h : Bin E y) :
      ComputableTidilyInPolyTime (fun a => field (b a) (y a)) E encBits :=
    mapBits (f := fun a i => (y a).testBit i) hb (binary_testBit (h.comp (fst _ _)) (snd _ _))
  have v := ComputableInPolyTime.intBin_toNat.tidy
  exact bitsAppend (w _ (v.comp hx)) (w _ (v.comp (ComputableInPolyTime.intBin_neg.tidy.comp hx)))

def cov (b : ℕ) (s g r : Ratio) :=
  let a := square s - square r
  let k := square g
  let bot := a-k
  let root := sqrtQ bot
  signed b a ++ signed b (k + FixedPoint.div 64 (FixedPoint.mul 64 k k) bot) ++
    signed b (FixedPoint.div 64 (-k) root) ++ signed b root

variable {s g r : A → Ratio}
theorem cov_pt (hb : Unary E b) (hs : ComputableTidilyInPolyTime s E encRatio)
    (hg : ComputableTidilyInPolyTime g E encRatio) (hr : ComputableTidilyInPolyTime r E encRatio) :
    ComputableTidilyInPolyTime (fun x => cov (b x) (s x) (g x) (r x)) E encBits := by
  have a := ComputableInPolyTime.intBin_sub' (square_pt hs).computableInPolyTime
    (square_pt hr).computableInPolyTime
  have c := (square_pt hg).computableInPolyTime
  have z := ComputableInPolyTime.intBin_sub' a c
  have d := sqrt_pt z
  have al := ComputableInPolyTime.intBin_add' c (div_pt (mul_pt c c) z)
  have cr := div_pt (ComputableInPolyTime.intBin_neg.comp c) d
  exact bitsAppend (bitsAppend (bitsAppend (signed_pt hb a.tidy) (signed_pt hb al.tidy))
    (signed_pt hb cr.tidy)) (signed_pt hb d.tidy)

theorem cov_eq (p : Params) (b t seed : ℕ) (g r : ℚ) :
    let d := Tables.data p t g r seed
    cov b (pair p.sigma) (pair g) (pair r) =
      bits (realPins b) d.baseQ ++ bits (realPins b) d.alphaQ ++
      bits (realPins b) d.crossQ ++ bits (realPins b) d.bottomQ := by
  simp only [cov,square_eq,signed_eq,Tables.data]

end ExpLUTSaved.Uniform.RationalTape
