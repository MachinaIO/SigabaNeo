import SigabaNeoStd.Circuit.Ops.Blocks
import SigabaNeoStd.Lattices.RingSampler
import SigabaNeoStd.Lattices.Automorphism.LUT
import SigabaNeoStd.Lattices.Automorphism.Instance
import SigabaNeoStd.Lattices.Homomorphic.BinaryDigits
import SigabaNeoStd.Lattices.Decode

/-!
# Circuit operations over negacyclic rings with Mersenne modulus

These total components have no oracle. Their meanings operate on lists of port elements.
The fixed-tape Gaussian component is defined in `SigabaNeoStd.Circuit.RingOps.Gaussian`.

**Conventions.** These follow `SigabaNeo.Circuit.Component`. Parameters come first, in the order of
`params`, then one word per input port. A port of `count` elements of `width` bits is one word of
`count * width` bits, the elements in order, each element big-endian (most significant bit
first). A port of width `1` holds a bit string. Outputs use the same layout.

**Ring elements.** The ring is `R = ℤ_{2^K − 1}[X]/(X^N + 1)` (`RR N K`). An element is `N`
consecutive elements of `K` bits, coefficient `i` at position `i`; an input coefficient is read
modulo `2^K − 1` (so both `0` and `2^K − 1` stand for zero, `relem`); an output coefficient is
the canonical representative (`rcoefs`). A port of `n` ring elements has `n N` elements; element
`r` occupies positions `r N … r N + N − 1`. Matrices are row-major. `g_i = 2^i` is the gadget
(`gad`), `d_i(a)` the ring element of the `i`-th binary digits of the coefficients of `a`
(`binaryDigit`), and `σ_e = σ_{g^e}` with `g = 1 + 2N/W` (`sigmaE`; the exponent `e` is a
parameter, `W − j` when the flag `neg` is `1`).

Random bits are consumed in order: the coins of coefficient `0` of element `0` first, and so on.

| Component | params | inputs | outputs | rand | meaning |
| --- | --- | --- | --- | --- | --- |
| `RAdd` | `n N K` | `x y : n N × K` | `z : n N × K` | 0 | `z_r = x_r + y_r` |
| `RSub` | `n N K` | `x y : n N × K` | `z : n N × K` | 0 | `z_r = x_r − y_r` |
| `MatMulT` | `m n p N K` | `X : m n N`, `Y : p n N` | `Z : m p N` | 0 | `Z_{ab} = Σ_c X_{ac} Y_{bc}` |
| `VecMat` | `m n N K` | `x : m N`, `M : m n N` | `y : n N` | 0 | `y_c = Σ_a x_a M_{ac}` |
| `Aut` | `n N K W j neg` | `x : n N` | `y : n N` | 0 | `y_r = σ_{g^e}(x_r)`, `e = j` or `W − j` |
| `GInvT` | `n N K` | `M : 2 n N` | `V : n (2K) N` | 0 | `V_{c,(r,i)} = d_i(M_{r,c})` |
| `GDec` | `n N K` | `y : n N` | `z : n K N` | 0 | `z_{e,i} = d_i(y_e)` |
| `ScaleG` | `m N K` | `u : m N`, `x : 2 N` | `y : m (2K) N` | 0 | `y_{k,(r,i)} = u_k x_r g_i` |
| `MonoMul` | `N K E m` | `x : 1 × E` | `y : N × K` | 0 | `X^{m x}` |
| `LutCoefs` | `N K b E` | `L : 2^b × E`, `mode : 1` | `c : 2^b N × K` | 0 | `α_{g^j,L}` (`mode = 0`) or `v_{g^j,L}` |
| `Decode` | `N K` | `v : N × K` | `μ : 1` | 0 | `decodeZMod` of coefficient `0` |
| `EncBit` | `N K` | `μ : 1` | `y : N × K` | 0 | `μ 2^{K − 1}` |
| `SampleU` | `n N K` | — | `x : n N × K` | `n N K` | coefficients `uCoef` |
| `SampleBit` | `n N K` | — | `x : n N × K` | `n` | constant elements `0` or `1` |
| `SampleCBD` | `n N K eta` | — | `x : n N × K` | `2 eta n N` | coefficients `cbdCoef` |
| `SampleFlood` | `n N K B` | — | `x : n N × K` | `B n N` | coefficients `floodCoef` (uniform in `[0, 2^B)`) |
| `SampleGaussian` | `n N K X` | — | `x : n N × K` | `n N · tapeBits X` | finite Gaussian coefficients `gaussCoef` |
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Ops SigabaNeo.Lattices Cslib

/-! ### Ring elements -/

/-- The modulus `2^K − 1`. -/
abbrev modQ (K : ℕ) : ℕ := 2 ^ K - 1

/-- The ring `ℤ_{2^K − 1}[X]/(X^N + 1)`. -/
abbrev RR (N K : ℕ) := Negacyclic (ZMod (modQ K)) N

/-- The ring element of the first `N` elements of `xs` (missing ones are `0`), each read modulo
`2^K − 1`. -/
def relem (N K : ℕ) (xs : List ℕ) : RR N K :=
  Negacyclic.ofCoeffs fun i => ((xs.getD i 0 : ℕ) : ZMod (modQ K))

/-- Ring element `r` of a port. -/
def relems (N K : ℕ) (xs : List ℕ) (r : ℕ) : RR N K := relem N K (xs.drop (r * N))

/-- The canonical coefficients of a ring element. -/
def rcoefs (N K : ℕ) (a : RR N K) : List ℕ := List.ofFn fun i => (a.coeffs i).val % 2 ^ K

/-- The elements of `n` ring elements. -/
def rlist (N K n : ℕ) (f : ℕ → RR N K) : List ℕ := (List.range n).flatMap fun r => rcoefs N K (f r)

/-- The gadget entry `g_i = 2^i` (`binaryDigits`). -/
def gad (N K i : ℕ) : RR N K := algebraMap (ZMod (modQ K)) (RR N K) (2 ^ i)

/-- `σ_{g^e}`, `g = 1 + 2N/W`. -/
def sigmaE (N K W e : ℕ) (a : RR N K) : RR N K := aut N (gGen N W ^ e) a

/-- The table coefficient `W⁻¹ Σ_{i<W} c_i σ_{g^j}(X^{2N − i})`, `W = 2^b`, `W⁻¹ = 2^{K − b}`
(`ExpRing.lutCoef` of `expRingMersenne`). -/
def lutc (N K b : ℕ) (c : ℕ → RR N K) (j : ℕ) : RR N K :=
  algebraMap (ZMod (modQ K)) (RR N K) ((2 : ZMod (modQ K)) ^ (K - b)) *
    ∑ i ∈ Finset.range (2 ^ b), c i * sigmaE N K (2 ^ b) j (monoX N ^ (2 * N - i))

/-! ### Coefficient samplers

Coefficient `k` of a sampler port reads block `k` of the coin tape.
-/

/-- A word of `K` bits reduced modulo the ring modulus. -/
def uCoef (K : ℕ) (bs : List Bool) : ZMod (modQ K) := RingSampler.word (modQ K) K bs

/-- A centered binomial coefficient from `2 η` coins. -/
def cbdCoef (K η : ℕ) (bs : List Bool) : ZMod (modQ K) := RingSampler.cbdCoef (modQ K) η bs

/-- A flooding word of `B` bits reduced modulo the ring modulus. -/
def floodCoef (K B : ℕ) (bs : List Bool) : ZMod (modQ K) := RingSampler.word (modQ K) B bs

/-- `n N` coefficients from `c` coins each, by a value function. -/
def sampleCoefs (N K n c : ℕ) (f : List Bool → ZMod (modQ K)) (cs : List Bool) : List ℕ :=
  (List.range (n * N)).map fun k => (f (CoinBlocks.block c cs k)).val % 2 ^ K

/-! ### Arithmetic -/

/-- `RAdd⟨n, N, K⟩`: `z_r = x_r + y_r`. -/
def RAdd : Component where
  name := "RAdd"
  params := ["n", "N", "K"]
  inputs := [pt "x" (.mul "n" "N") "K", pt "y" (.mul "n" "N") "K"]
  outputs := [pt "z" (.mul "n" "N") "K"]
  meaning ps xs _ :=
    let n := par ps 0; let N := par ps 1; let K := par ps 2
    [rlist N K n fun r => relems N K (port xs 0) r + relems N K (port xs 1) r]

/-- `RSub⟨n, N, K⟩`: `z_r = x_r − y_r`. -/
def RSub : Component where
  name := "RSub"
  params := ["n", "N", "K"]
  inputs := [pt "x" (.mul "n" "N") "K", pt "y" (.mul "n" "N") "K"]
  outputs := [pt "z" (.mul "n" "N") "K"]
  meaning ps xs _ :=
    let n := par ps 0; let N := par ps 1; let K := par ps 2
    [rlist N K n fun r => relems N K (port xs 0) r - relems N K (port xs 1) r]

/-- `MatMulT⟨m, n, p, N, K⟩`: `Z_{ab} = Σ_{c<n} X_{ac} Y_{bc}` for `X : m × n`, `Y : p × n`. -/
def MatMulT : Component where
  name := "MatMulT"
  params := ["m", "n", "p", "N", "K"]
  inputs := [pt "X" (.mul (.mul "m" "n") "N") "K", pt "Y" (.mul (.mul "p" "n") "N") "K"]
  outputs := [pt "Z" (.mul (.mul "m" "p") "N") "K"]
  meaning ps xs _ :=
    let m := par ps 0; let n := par ps 1; let p := par ps 2; let N := par ps 3; let K := par ps 4
    [rlist N K (m * p) fun r => ∑ c ∈ Finset.range n,
      relems N K (port xs 0) (r / p * n + c) * relems N K (port xs 1) (r % p * n + c)]

/-- `VecMat⟨m, n, N, K⟩`: `y_c = Σ_{a<m} x_a M_{ac}` for `M : m × n`. -/
def VecMat : Component where
  name := "VecMat"
  params := ["m", "n", "N", "K"]
  inputs := [pt "x" (.mul "m" "N") "K", pt "M" (.mul (.mul "m" "n") "N") "K"]
  outputs := [pt "y" (.mul "n" "N") "K"]
  meaning ps xs _ :=
    let m := par ps 0; let n := par ps 1; let N := par ps 2; let K := par ps 3
    [rlist N K n fun c => ∑ a ∈ Finset.range m,
      relems N K (port xs 0) a * relems N K (port xs 1) (a * n + c)]

/-- `Aut⟨n, N, K, W, j, neg⟩`: `y_r = σ_{g^e}(x_r)` with `e = j` (`neg = 0`) or `e = W − j`
(`neg = 1`), `g = 1 + 2N/W`. -/
def Aut : Component where
  name := "Aut"
  params := ["n", "N", "K", "W", "j", "neg"]
  inputs := [pt "x" (.mul "n" "N") "K"]
  outputs := [pt "y" (.mul "n" "N") "K"]
  meaning ps xs _ :=
    let n := par ps 0; let N := par ps 1; let K := par ps 2; let W := par ps 3
    [rlist N K n fun r => sigmaE N K W (expOf W (par ps 4) (par ps 5)) (relems N K (port xs 0) r)]

/-- `GInvT⟨n, N, K⟩`: for a `2 × n` matrix `M`, the `n × 2K` matrix
`V_{c,(r,i)} = d_i(M_{r,c})` (column `(r, i)` at position `r K + i`): the transpose of
`G⁻¹(M)`. -/
def GInvT : Component where
  name := "GInvT"
  params := ["n", "N", "K"]
  inputs := [pt "M" (.mul (.mul 2 "n") "N") "K"]
  outputs := [pt "V" (.mul (.mul "n" (.mul 2 "K")) "N") "K"]
  meaning ps xs _ :=
    let n := par ps 0; let N := par ps 1; let K := par ps 2
    [rlist N K (n * (2 * K)) fun q =>
      binaryDigit (relems N K (port xs 0) (q % (2 * K) / K * n + q / (2 * K))) (q % K)]

/-- `GDec⟨n, N, K⟩`: the binary decomposition `z_{e,i} = d_i(y_e)` (position `e K + i`). -/
def GDec : Component where
  name := "GDec"
  params := ["n", "N", "K"]
  inputs := [pt "y" (.mul "n" "N") "K"]
  outputs := [pt "z" (.mul (.mul "n" "K") "N") "K"]
  meaning ps xs _ :=
    let n := par ps 0; let N := par ps 1; let K := par ps 2
    [rlist N K (n * K) fun q => binaryDigit (relems N K (port xs 0) (q / K)) (q % K)]

/-- `ScaleG⟨m, N, K⟩`: `y_{k,(r,i)} = u_k x_r g_i`, the rows `(u_k x) G`. -/
def ScaleG : Component where
  name := "ScaleG"
  params := ["m", "N", "K"]
  inputs := [pt "u" (.mul "m" "N") "K", pt "x" (.mul 2 "N") "K"]
  outputs := [pt "y" (.mul (.mul "m" (.mul 2 "K")) "N") "K"]
  meaning ps xs _ :=
    let m := par ps 0; let N := par ps 1; let K := par ps 2
    [rlist N K (m * (2 * K)) fun q =>
      relems N K (port xs 0) (q / (2 * K)) * relems N K (port xs 1) (q % (2 * K) / K) *
        gad N K (q % K)]

/-- `MonoMul⟨N, K, E, m⟩`: the monomial `X^{m x}` for the `E`-bit input `x`. -/
def MonoMul : Component where
  name := "MonoMul"
  params := ["N", "K", "E", "m"]
  inputs := [pt "x" 1 "E"]
  outputs := [pt "y" "N" "K"]
  meaning ps xs _ :=
    let N := par ps 0; let K := par ps 1
    [rcoefs N K (monoX N ^ (par ps 3 * elem xs 0))]

/-- `LutCoefs⟨N, K, b, E⟩`: the `W = 2^b` coefficients of the table `L` (`W` entries of `E` bits),
`α_{g^j,L} = W⁻¹ Σ_i X^{L(i)} σ_{g^j}(X^{2N − i})` when `mode = 0` and
`v_{g^j,L} = W⁻¹ Σ_i L(i) σ_{g^j}(X^{2N − i})` otherwise (Lemma 8). -/
def LutCoefs : Component where
  name := "LutCoefs"
  params := ["N", "K", "b", "E"]
  inputs := [pt "L" (.pow2 "b") "E", pt "mode" 1 1]
  outputs := [pt "c" (.mul (.pow2 "b") "N") "K"]
  meaning ps xs _ :=
    let N := par ps 0; let K := par ps 1; let b := par ps 2
    let L := port xs 0
    [rlist N K (2 ^ b) fun j =>
      if elem xs 1 = 0 then lutc N K b (fun i => monoX N ^ L.getD i 0) j
      else lutc N K b (fun i => ((L.getD i 0 : ℕ) : RR N K)) j]

/-- `Decode⟨N, K⟩`: the bit of a ring element (`decodeZMod` of its constant coefficient,
`decodeBit`). -/
def Decode : Component where
  name := "Decode"
  params := ["N", "K"]
  inputs := [pt "v" "N" "K"]
  outputs := [pt "mu" 1 1]
  meaning ps xs _ :=
    let K := par ps 1
    [[(decodeZMod (modQ K) (((port xs 0).getD 0 0 : ℕ) : ZMod (modQ K))).toNat]]

/-- `EncBit⟨N, K⟩`: the message bit `μ` as the ring element `μ ⌊q/2⌉ = μ 2^{K − 1}`. -/
def EncBit : Component where
  name := "EncBit"
  params := ["N", "K"]
  inputs := [pt "mu" 1 1]
  outputs := [pt "y" "N" "K"]
  meaning ps xs _ :=
    let N := par ps 0; let K := par ps 1
    [rcoefs N K (if elem xs 0 = 0 then 0 else algebraMap (ZMod (modQ K)) (RR N K) (2 ^ (K - 1)))]

/-! ### Samplers -/

/-- `SampleU⟨n, N, K⟩`: `n` ring elements with coefficients `uCoef` of `K` coins each. -/
def SampleU : Component where
  name := "SampleU"
  params := ["n", "N", "K"]
  inputs := []
  outputs := [pt "x" (.mul "n" "N") "K"]
  rand := .mul (.mul "n" "N") "K"
  meaning ps _ cs :=
    let n := par ps 0; let N := par ps 1; let K := par ps 2
    [sampleCoefs N K n K (uCoef K) cs]

/-- `SampleBit⟨n, N, K⟩`: `n` constant ring elements `0` or `1`, one coin each. -/
def SampleBit : Component where
  name := "SampleBit"
  params := ["n", "N", "K"]
  inputs := []
  outputs := [pt "x" (.mul "n" "N") "K"]
  rand := "n"
  meaning ps _ cs :=
    let n := par ps 0; let N := par ps 1; let K := par ps 2
    [rlist N K n fun r => bitVal (CoinBlocks.bit cs r)]

/-- `SampleCBD⟨n, N, K, eta⟩`: coefficients `cbdCoef` of `2 eta` coins each. -/
def SampleCBD : Component where
  name := "SampleCBD"
  params := ["n", "N", "K", "eta"]
  inputs := []
  outputs := [pt "x" (.mul "n" "N") "K"]
  rand := .mul (.mul "n" "N") (.mul 2 "eta")
  meaning ps _ cs :=
    let n := par ps 0; let N := par ps 1; let K := par ps 2; let η := par ps 3
    [sampleCoefs N K n (2 * η) (cbdCoef K η) cs]

/-- `SampleFlood⟨n, N, K, B⟩`: coefficients `floodCoef` of `B` coins each. -/
def SampleFlood : Component where
  name := "SampleFlood"
  params := ["n", "N", "K", "B"]
  inputs := []
  outputs := [pt "x" (.mul "n" "N") "K"]
  rand := .mul (.mul "n" "N") "B"
  meaning ps _ cs :=
    let n := par ps 0; let N := par ps 1; let K := par ps 2; let B := par ps 3
    [sampleCoefs N K n B (floodCoef K B) cs]

end SigabaNeo.Circuit.RingOps
