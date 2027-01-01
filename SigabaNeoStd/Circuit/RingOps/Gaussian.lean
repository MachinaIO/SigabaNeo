import SigabaNeoStd.Circuit.RingOps.Shapes
import SigabaNeoStd.Lattices.Trapdoor.MP12.Tape

/-!
# Gaussian perturbation coefficients

The sampler takes one independent fixed tape per coefficient. The public
precision x controls both the distribution width and the error budget.
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Ops SigabaNeo.Lattices.Trapdoor.MP12

def gaussianBits (x : Size) : Size :=
  let h := 2*x
  let t := 4*x * (h+h+h)
  8*x*x * (1 + (x*x + h) + x*t)

@[simp] theorem gaussianBits_eval (x : Size) (κ : ℕ) (e : String → ℕ) :
    (gaussianBits x).eval κ e = Dyadic.tapeBits (x.eval κ e) := rfl

def gaussCoef (K X : ℕ) (cs : List Bool) : ZMod (modQ K) :=
  Dyadic.coeff (modQ K) X cs

/-- Read row `r` of the Gaussian sampler from its coefficient tape. -/
def gaussianRing (N K X : ℕ) (cs : List Bool) (r : ℕ) : RR N K :=
  Lattices.RingSampler.ringOf N (modQ K) (Dyadic.tapeBits X) (gaussCoef K X)
    (CoinBlocks.block (N * Dyadic.tapeBits X) cs r)

def SampleGaussian : Component where
  name := "SampleGaussian"
  params := ["n", "N", "K", "X"]
  inputs := []
  outputs := [pt "x" (.mul "n" "N") "K"]
  rand := .mul (.mul "n" "N") (gaussianBits "X")
  meaning ps _ cs :=
    let n := par ps 0
    let N := par ps 1
    let K := par ps 2
    let X := par ps 3
    [sampleCoefs N K n (Dyadic.tapeBits X) (gaussCoef K X) cs]

theorem outShape_SampleGaussian (n N K X : ℕ) : OutShape SampleGaussian [n,N,K,X] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl)
    (fun _ _ => by simp [SampleGaussian, Component.env, pt, Size.eval, par, List.lookup_cons, sampleCoefs])
    (fun _ _ y hy => by simpa [SampleGaussian, Component.env, pt, Size.eval, par,
      List.lookup_cons] using sampleCoefs_lt _ _ _ _ _ _ y hy)

theorem SampleGaussian.shaped : SampleGaussian.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, N, K, X], _ => exact outShape_SampleGaussian _ _ _ _ xs cs

end SigabaNeo.Circuit.RingOps
