import PE.ExpLUT.Practical.CircuitUniformDigitBits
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

def covariance (σ g r : Ratio) :=
  let a := square σ - square r
  let k := square g
  let bot := a-k
  let root := sqrtQ bot
  max a.natAbs.size (max (k + FixedPoint.div 64 (FixedPoint.mul 64 k k) bot).natAbs.size
    (max (FixedPoint.div 64 (-k) root).natAbs.size root.natAbs.size))

include hs hg hr in
theorem covariance_pt : Unary E (fun x => covariance (σ x) (g x) (r x)) := by
  have a := ComputableInPolyTime.intBin_sub' (square_pt hs).computableInPolyTime
    (square_pt hr).computableInPolyTime
  have c := (square_pt hg).computableInPolyTime
  have z := ComputableInPolyTime.intBin_sub' a c
  have d := sqrt_pt z
  have al := ComputableInPolyTime.intBin_add' c (div_pt (mul_pt c c) z)
  have cr := div_pt (ComputableInPolyTime.intBin_neg.comp c) d
  exact unary_max.comp (prod (mag_pt a.tidy) (unary_max.comp (prod (mag_pt al.tidy)
    (unary_max.comp (prod (mag_pt cr.tidy) (mag_pt d.tidy))))))

theorem covariance_eq (p : Params) (i m : ℕ) (g r : ℚ) :
    covariance (pair p.sigma) (pair g) (pair r) = (Tables.data p i g r m).coeffBits := by
  simp only [covariance,square_eq,KeyNet.Data.coeffBits,Tables.data,List.toFinset_cons,
    List.toFinset_nil,Finset.sup_insert,Finset.sup_empty,bot_eq_zero,Nat.max_zero]

def size (d β : ℕ) (qs : List ℕ) (σ g r : Ratio) (m : ℕ) :=
  65 + 64*qs.length + (2*m+1).size + covariance σ g r + 65 +
    (sh (q64 σ).toNat + sh (q64 r).toNat + digits qs d β (q64 g).toNat) + bitsG d β

include hs hg hr in
theorem capacity_pt (hd : Unary E d) (hb : Bin E b)
    (hq : ComputableTidilyInPolyTime q E (encList encNat)) (hm : Bin E n) :
    Unary E (fun x => size (d x) (b x) (q x) (σ x) (g x) (r x) (n x)) := by
  have x := unary_mul.comp (prod (const 64) ((length_list _).comp hq))
  have y := RationalTape.Auto.size_pt (binary_add' (binary_mul' (const 2) hm) (const 1))
  have a := unary_add.comp (prod (unary_add.comp (prod (const 65) x)) y)
  have z := unary_add.comp (prod (unary_add.comp (prod a (covariance_pt hs hg hr))) (const 65))
  have j := unary_add.comp (prod (sh_pt (sigma_pt hs)) (sh_pt (sigma_pt hr)))
  have s := unary_add.comp (prod j (digits_pt hq hd hb (sigma_pt hg)))
  exact unary_add.comp (prod (unary_add.comp (prod z s)) (bitsG_pt hd hb))

theorem size_eq (h : FinitePE.Fits p) (i m : ℕ) (g r : ℚ) :
    size p.digitsPerLimb p.betaG p.qPrimes (pair p.sigma) (pair g) (pair r) m =
      (Tables.data p i g r m).bits := by
  rw [size,KeyNet.Data.bits,covariance_eq p i m g r,rot_bits h,KeyNet.Data.scaleBits,sh_eq,
    digits_eq g h,bitsG_eq,sigma_eq]
  rfl

end RationalTape.Auto
end ExpLUTSaved.Uniform
