import PE.ExpLUT.Practical.CircuitUniformRoots

/-! Public constants for the project profiles, evaluated with the project's
integer arithmetic, without any rounded-real or ideal PMF oracle. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Tables
open SpectralSampler PreimageSampling FixedPoint
variable {p : Params} {P : Profile p}

def squareQ (x : ℚ) := FixedPoint.mul 64 (raw x) (raw x)

theorem square_ok (e : bits P = 64) (x : ℚ) :
    decode 64 (squareQ x) = square P x := by
  rw [squareQ,mul_eq,raw_ok,square,e,pow_two]

def digit (p : Params) (g : ℚ) (e : GPV.Event p) : ℕ :=
  let u := BlockSampler.IntegerTable.unit
  let j := e.2.2.val
  let s := sigma g
  let norm (i : ℕ) := sqrtRaw 64 (GPV.normSq p i * u)
  if j = 0 then s * norm (p.digitsPerLimb - 1) / u / p.qPrimes.get e.1
  else (s * norm (j-1) / u) * u / norm j

def data (p : Params) (depth : ℕ) (g r : ℚ) (seed : ℕ) : KeyNet.Data p :=
  let b := squareQ p.sigma - squareQ r
  let k := squareQ g
  let bot := b-k
  let rootQ := sqrtQ bot
  ⟨roots p depth,b,k + FixedPoint.div 64 (FixedPoint.mul 64 k k) bot,
    FixedPoint.div 64 (-k) rootQ,rootQ,seed,sigma r,digit p g⟩

theorem data_ok (d : ℕ) (e : bits P = 64) (h : P.roots = FinitePE.quantizedRoots p d) :
    KeyNet.Matches (data p d P.gadgetStd P.roundingStd P.seedCut) P := by
  have b : decode 64 (squareQ p.sigma - squareQ P.roundingStd) = base P := by
    rw [sub_exact,square_ok e,square_ok e]; rfl
  have bt : decode 64 (squareQ p.sigma - squareQ P.roundingStd - squareQ P.gadgetStd) =
      bottom P := by rw [sub_exact,b,square_ok e]; rfl
  have sq : decode 64 (sqrtQ (squareQ p.sigma - squareQ P.roundingStd - squareQ P.gadgetStd)) =
      bottomRoot P := by rw [sqrt_ok,bt,bottomRoot,e]
  refine ⟨?_,?_,b,?_,?_,sq,rfl,sigma_ok _,?_⟩
  · intro j i
    rw [h]
    exact congrArg Complex.re (roots_ok d j i)
  · intro j i
    rw [h]
    exact congrArg Complex.im (roots_ok d j i)
  · dsimp only [data,alpha]
    rw [add_exact,div_ok,mul_eq,bt,square_ok e,e]
  · dsimp only [data,cross]
    have neg (z : ℤ) : decode 64 (-z) = -decode 64 z := by simp [decode,neg_div]
    rw [div_ok,sq,neg,square_ok e,e]
  · intro i
    simp only [data,digit,BlockSampler.gadgetSigma,sigma_ok]

def profileData (p : Params) (d : ℕ) := data p d
  ((p.betaG + 1 : ℚ) * trapdoorStdDev) trapdoorStdDev (24 * 2^48)

open FinitePE

theorem small_ok : KeyNet.Matches (profileData small 3) smallProfile :=
  data_ok (P := smallProfile) 3 rfl rfl
theorem noisy_ok : KeyNet.Matches (profileData smallNoisy 3) noisyProfile :=
  data_ok (P := noisyProfile) 3 rfl rfl
theorem calendar_ok : KeyNet.Matches (profileData calendar 14) calendarProfile :=
  data_ok (P := calendarProfile) 14 rfl rfl

def parameters (p : Params) (d : ℕ) (s : Schedule) :=
  Public.pack (profileData p d) factors s

def classical := Schedule.classical (Vector.ofFn factors)

@[macro_inline] def certified {d : ℕ} (s : Schedule) (h : Fits p)
    (z : BlockSampler.Initialized P factors) (a : KeyNet.Matches (profileData p d) P) :
    (parameters p d s).Certificate :=
  Public.certify _ (P := P) h (by unfold parameters; rw [Public.pack_data]; exact a)
    (by unfold parameters; rw [Public.pack_table]; exact z)

def smallCert (s : Schedule) : (parameters small 3 s).Certificate :=
  certified s small_fits smallInitialized small_ok

def noisyCert (s : Schedule) : (parameters smallNoisy 3 s).Certificate :=
  certified s noisy_fits noisyInitialized noisy_ok

def calendarCert (s : Schedule) : (parameters calendar 14 s).Certificate :=
  certified s calendar_fits calendarInitialized calendar_ok

end Tables
end ExpLUTSaved.Uniform
