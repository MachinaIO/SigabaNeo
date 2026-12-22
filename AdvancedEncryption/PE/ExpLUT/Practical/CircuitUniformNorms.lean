import PE.ExpLUT.Practical.CircuitUniformRational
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

open BlockSampler.IntegerTable (unit)
abbrev Bin (E : A ↪ List Bool) (x : A → ℕ) := ComputableTidilyInPolyTime x E encNat
abbrev Unary (E : A ↪ List Bool) (x : A → ℕ) := ComputableTidilyInPolyTime x E encUnary

def series (b i : ℕ) := ((List.range (i+1)).map fun j => b^(2*j)).sum
def norm (b i : ℕ) := sqrtRaw 64 (series b i * unit)

def width (b d q j s : ℕ) :=
  if j = 0 then s * norm b (d - 1) / unit / q
  else (s * norm b (j-1) / unit) * unit / norm b j

theorem norm_eq (p : Params) (i : ℕ) :
    norm p.betaG i = sqrtRaw 64 (GPV.normSq p i * unit) := by
  have e : series p.betaG i = GPV.normSq p i := by
    rw [GPV.normSq,←List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    rfl
  rw [norm,e]

theorem width_eq (p : Params) (g : ℚ) (e : GPV.Event p) :
    width p.betaG p.digitsPerLimb (p.qPrimes.getD e.1.val 0) e.2.2.val (q64 (pair g)).toNat =
      digit p g e := by
  simp only [width,norm_eq,digit,sigma_eq,List.getD,List.getElem?_eq_getElem e.1.isLt]
  rfl

variable {b d i q j s : A → ℕ}
theorem series_pt (hb : Bin E b) (hi : Unary E i) : Bin E (fun x => series (b x) (i x)) := by
  have a : Unary E (fun x => i x+1) := by unfold Unary at *; fun_prop
  have u := mapWithInput (f := fun x j => b x ^ (2*j)) (range.comp a)
    (binary_pow' (hb.comp (fst _ _)) (by fun_prop))
  exact ComputableInPolyTime.binary_sum.tidy.comp u

theorem norm_pt (hb : Bin E b) (hi : Unary E i) : Bin E (fun x => norm (b x) (i x)) := by
  simp only [norm,sqrtRaw,isqrt_eq]
  exact (ComputableInPolyTime.binary_sqrt'
    (binary_mul' (binary_mul' (series_pt hb hi) (const _)) (const _)).computableInPolyTime).tidy

theorem width_pt (hb : Bin E b) (hd : Unary E d) (hq : Bin E q) (hj : Unary E j) (hs : Bin E s) :
    Bin E (fun x => width (b x) (d x) (q x) (j x) (s x)) := by
  have u := norm_pt hb (unary_sub.comp (prod hd (const 1)))
  have v := norm_pt hb (unary_sub.comp (prod hj (const 1)))
  exact ite_decide (decide_eq' hj (const 0))
    (binary_div' (binary_div' (binary_mul' hs u) (const _)) hq)
    (binary_div' (binary_mul' (binary_div' (binary_mul' hs v) (const _)) (const _)) (norm_pt hb hj))

end ExpLUTSaved.Uniform.RationalTape
