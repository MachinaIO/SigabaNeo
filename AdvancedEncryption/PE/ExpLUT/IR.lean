import PE.ExpLUT.Dims
import PE.ExpLUT.Samplers
import PE.GrowingBranchingProgram
import SigabaNeo.Trusted.Program
import SigabaNeoStd.Lattices.Automorphism.LUT
import SigabaNeoStd.Lattices.Automorphism.Instance
import SigabaNeoStd.Lattices.Homomorphic.BinaryDigits
import SigabaNeoStd.Lattices.Decode

/-!
# The IRs of the ExpLUT implementation graph

Every IR that the ExpLUT graph (`PE.ExpLUT.Graph`: `setup`, `enc`, `keyGen`, `dec`, `Sim`) calls.
Each `require` is `true` (every IR is total) and each `meaning` is a plain Lean function, so that
the implementations (`PE.ExpLUT.Impl`) can be checked against
them directly. No IR has an oracle.

**Conventions.** These follow `SigabaNeo.Graph.IR`. Parameters come first, in the order of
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

| IR | params | inputs | outputs | rand | meaning |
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
| `RotBlocks` | `W m w s neg` | `x : W m × w` | `y : W m × w` | 0 | block `i` to block `(i + s) mod W` (`W − s` if `neg`) |
| `InBox` | `n N K B C` | `x : n N × K` | `ok : 1` | 0 | every centered coefficient `c` has `|c| ≤ 2^{B−1} − 1 − 2^C` |
| `Mask` | `n w` | `c : 1`, `x : n × w` | `y : n × w` | 0 | `x` if `c ≠ 0`, else zeros |
| `SampleU` | `n N K` | — | `x : n N × K` | `n N K` | coefficients `uCoef` |
| `SampleBit` | `n N K` | — | `x : n N × K` | `n` | constant elements `0` or `1` |
| `SampleCBD` | `n N K eta` | — | `x : n N × K` | `2 eta n N` | coefficients `cbdCoef` |
| `SampleFlood` | `n N K B` | — | `x : n N × K` | `B n N` | coefficients `floodCoef` (uniform in `[0, 2^B)`) |
| `SampleBox` | `n N K B` | — | `x : n N × K` | `B n N` | coefficients `boxCoef` (uniform in `[−2^{B−1}, 2^{B−1})`) |
| `Field` | `L Wl n j M x` | `w : L × 1`, `l : 1 × Wl` | `y : M × 1`, `k : 1 × Wl`, `ok : 1` | 0 | field `j` of an `n`-tuple (`parseTuple`) |
| `TableParse` | `S b T M Wl` | `w : M × 1`, `l : 1 × Wl` | `ok : 1`, `tab : T 2^b × b`, `mode : T × 1` | 0 | the lookup tables of a table word |
| `Pack` | `n w` | `x : n w × 1` | `y : n × w` | 0 | words from bits |
| `Unpack` | `n w` | `y : n × w` | `x : n w × 1` | 0 | bits of words |
| `Frame` | `n` | `x : n × 1` | `y : 2n + 1 × 1` | 0 | `1 x₀ … 1 x_{n−1} 0` |
| `Const` | `w c` | — | `y : 1 × w` | 0 | `c mod 2^w` |

The value functions of the samplers (`uCoef`, `cbdCoef`, `floodCoef`, `boxCoef`, and `bitVal` of a
coin) and the box test of `InBox` are those of `PE.ExpLUT.Samplers`.
-/

namespace AdvancedEncryption.ExpLUT.Arch

open SigabaNeo SigabaNeo.Graph SigabaNeo.Lattices Cslib
open AdvancedEncryption.PE.BranchingProgram

/-! ### Helpers (as in `SigabaNeoStd.Examples.Regev.IR`) -/

/-- Parameter `i`. -/
def par (ps : List ℕ) (i : ℕ) : ℕ := ps.getD i 0

/-- The elements of input port `i`. -/
def port (xs : List (List ℕ)) (i : ℕ) : List ℕ := xs.getD i []

/-- The single element of input port `i`. -/
def elem (xs : List (List ℕ)) (i : ℕ) : ℕ := (port xs i).headD 0

/-- A number from its bits, most significant first (`Program.ofBitsBE`). -/
def ofBits (bs : List Bool) : ℕ := Program.ofBitsBE bs

/-- `n` numbers of `w` bits read from a bit string, most significant bit first; missing bits are
`0`. -/
def chunks (n w : ℕ) (bs : List Bool) : List ℕ :=
  (List.range n).map fun k =>
    let c := (bs.drop (k * w)).take w
    ofBits (c ++ List.replicate (w - c.length) false)

/-- The bits of a list of `w`-bit numbers, most significant first. -/
def unchunk (w : ℕ) (xs : List ℕ) : List Bool := xs.flatMap (IR.bitsBE w)

/-- A bit string as elements of width `1`. -/
def bitsToNats (bs : List Bool) : List ℕ := bs.map Bool.toNat

/-- Elements of width `1` as a bit string (an element is `true` when nonzero). -/
def natsToBits (xs : List ℕ) : List Bool := xs.map (· != 0)

/-- `x`, cut and padded with zeros to `n` elements. -/
def fit (n : ℕ) (xs : List ℕ) : List ℕ := (xs ++ List.replicate n 0).take n

/-- A port of `count` elements of width `width`. -/
def pt (name : String) (count width : Size) : Port := { name, count, width }

/-- `n` zeros. -/
def zeros (n : ℕ) : List ℕ := List.replicate n 0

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

/-- The exponent `j`, or `W − j` when `neg = 1`. -/
def expOf (W j neg : ℕ) : ℕ := if neg = 1 then W - j else j

/-- The table coefficient `W⁻¹ Σ_{i<W} c_i σ_{g^j}(X^{2N − i})`, `W = 2^b`, `W⁻¹ = 2^{K − b}`
(`ExpRing.lutCoef` of `expRingMersenne`). -/
def lutc (N K b : ℕ) (c : ℕ → RR N K) (j : ℕ) : RR N K :=
  algebraMap (ZMod (modQ K)) (RR N K) ((2 : ZMod (modQ K)) ^ (K - b)) *
    ∑ i ∈ Finset.range (2 ^ b), c i * sigmaE N K (2 ^ b) j (monoX N ^ (2 * N - i))

/-! ### Sampler value functions and the box test

The value functions of `PE.ExpLUT.Samplers`, at raw parameters: with `q = 2^K − 1` they are
`Samplers.unifCoef`, `Samplers.cbdCoef`, `Samplers.floodCoef`, `Samplers.boxCoef` and
`Samplers.bitRing` by definition, and `inBoxCoef` is the coefficient test of `Samplers.smallBox`
(`famBall` of radius `2^{B−1} − 1 − 2^C`). Coefficient `k` of a sampler port (the coefficient
`k mod N` of ring element `⌊k / N⌋`) reads the `k`-th block of `c` coins (`Samplers.block`). -/

/-- A uniform-ish coefficient from `K` coins (`Samplers.unifCoef`). -/
def uCoef (K : ℕ) (bs : List Bool) : ZMod (modQ K) := (Samplers.beVal K bs : ZMod (modQ K))

/-- A `CBD(η)` coefficient from `2 η` coins (`Samplers.cbdCoef`). -/
def cbdCoef (K η : ℕ) (bs : List Bool) : ZMod (modQ K) := Samplers.cbdCoef (modQ K) η bs

/-- A flooding coefficient from `B` coins, uniform in `[0, 2^B)` (`Samplers.floodCoef`). -/
def floodCoef (K B : ℕ) (bs : List Bool) : ZMod (modQ K) := (Samplers.beVal B bs : ZMod (modQ K))

/-- A coefficient of the big key box from `B` coins, uniform in `[−2^{B−1}, 2^{B−1})`
(`Samplers.boxCoef`). -/
def boxCoef (K B : ℕ) (bs : List Bool) : ZMod (modQ K) :=
  (((Samplers.beVal B bs : ℕ) : ℤ) - 2 ^ (B - 1) : ℤ)

/-- The small key box on one coefficient: `|c| ≤ 2^{B−1} − 1 − 2^C` (`Samplers.smallBox`). -/
def inBoxCoef (K B C : ℕ) (c : ZMod (modQ K)) : Bool :=
  decide (zabs c ≤ 2 ^ (B - 1) - 1 - 2 ^ C)

/-- `n N` coefficients from `c` coins each, by a value function. -/
def sampleCoefs (N K n c : ℕ) (f : List Bool → ZMod (modQ K)) (cs : List Bool) : List ℕ :=
  (List.range (n * N)).map fun k => (f (Samplers.block c cs k)).val % 2 ^ K

/-! ### Arithmetic -/

/-- `RAdd⟨n, N, K⟩`: `z_r = x_r + y_r`. -/
def RAdd : IR where
  name := "RAdd"
  params := ["n", "N", "K"]
  inputs := [pt "x" (.mul "n" "N") "K", pt "y" (.mul "n" "N") "K"]
  outputs := [pt "z" (.mul "n" "N") "K"]
  meaning ps xs _ :=
    let n := par ps 0; let N := par ps 1; let K := par ps 2
    [rlist N K n fun r => relems N K (port xs 0) r + relems N K (port xs 1) r]

/-- `RSub⟨n, N, K⟩`: `z_r = x_r − y_r`. -/
def RSub : IR where
  name := "RSub"
  params := ["n", "N", "K"]
  inputs := [pt "x" (.mul "n" "N") "K", pt "y" (.mul "n" "N") "K"]
  outputs := [pt "z" (.mul "n" "N") "K"]
  meaning ps xs _ :=
    let n := par ps 0; let N := par ps 1; let K := par ps 2
    [rlist N K n fun r => relems N K (port xs 0) r - relems N K (port xs 1) r]

/-- `MatMulT⟨m, n, p, N, K⟩`: `Z_{ab} = Σ_{c<n} X_{ac} Y_{bc}` for `X : m × n`, `Y : p × n`. -/
def MatMulT : IR where
  name := "MatMulT"
  params := ["m", "n", "p", "N", "K"]
  inputs := [pt "X" (.mul (.mul "m" "n") "N") "K", pt "Y" (.mul (.mul "p" "n") "N") "K"]
  outputs := [pt "Z" (.mul (.mul "m" "p") "N") "K"]
  meaning ps xs _ :=
    let m := par ps 0; let n := par ps 1; let p := par ps 2; let N := par ps 3; let K := par ps 4
    [rlist N K (m * p) fun r => ∑ c ∈ Finset.range n,
      relems N K (port xs 0) (r / p * n + c) * relems N K (port xs 1) (r % p * n + c)]

/-- `VecMat⟨m, n, N, K⟩`: `y_c = Σ_{a<m} x_a M_{ac}` for `M : m × n`. -/
def VecMat : IR where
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
def Aut : IR where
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
def GInvT : IR where
  name := "GInvT"
  params := ["n", "N", "K"]
  inputs := [pt "M" (.mul (.mul 2 "n") "N") "K"]
  outputs := [pt "V" (.mul (.mul "n" (.mul 2 "K")) "N") "K"]
  meaning ps xs _ :=
    let n := par ps 0; let N := par ps 1; let K := par ps 2
    [rlist N K (n * (2 * K)) fun q =>
      binaryDigit (relems N K (port xs 0) (q % (2 * K) / K * n + q / (2 * K))) (q % K)]

/-- `GDec⟨n, N, K⟩`: the binary decomposition `z_{e,i} = d_i(y_e)` (position `e K + i`). -/
def GDec : IR where
  name := "GDec"
  params := ["n", "N", "K"]
  inputs := [pt "y" (.mul "n" "N") "K"]
  outputs := [pt "z" (.mul (.mul "n" "K") "N") "K"]
  meaning ps xs _ :=
    let n := par ps 0; let N := par ps 1; let K := par ps 2
    [rlist N K (n * K) fun q => binaryDigit (relems N K (port xs 0) (q / K)) (q % K)]

/-- `ScaleG⟨m, N, K⟩`: `y_{k,(r,i)} = u_k x_r g_i`, the rows `(u_k x) G`. -/
def ScaleG : IR where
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
def MonoMul : IR where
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
def LutCoefs : IR where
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
def Decode : IR where
  name := "Decode"
  params := ["N", "K"]
  inputs := [pt "v" "N" "K"]
  outputs := [pt "mu" 1 1]
  meaning ps xs _ :=
    let K := par ps 1
    [[(decodeZMod (modQ K) (((port xs 0).getD 0 0 : ℕ) : ZMod (modQ K))).toNat]]

/-- `EncBit⟨N, K⟩`: the message bit `μ` as the ring element `μ ⌊q/2⌉ = μ 2^{K − 1}`. -/
def EncBit : IR where
  name := "EncBit"
  params := ["N", "K"]
  inputs := [pt "mu" 1 1]
  outputs := [pt "y" "N" "K"]
  meaning ps xs _ :=
    let N := par ps 0; let K := par ps 1
    [rcoefs N K (if elem xs 0 = 0 then 0 else algebraMap (ZMod (modQ K)) (RR N K) (2 ^ (K - 1)))]

/-- `RotBlocks⟨W, m, w, s, neg⟩`: the `W` blocks of `m` elements rotated, block `i` to block
`(i + e) mod W` with `e = s` (`neg = 0`) or `e = W − s` (`neg = 1`). -/
def RotBlocks : IR where
  name := "RotBlocks"
  params := ["W", "m", "w", "s", "neg"]
  inputs := [pt "x" (.mul "W" "m") "w"]
  outputs := [pt "y" (.mul "W" "m") "w"]
  meaning ps xs _ :=
    let W := par ps 0; let m := par ps 1; let w := par ps 2
    let e := expOf W (par ps 3) (par ps 4)
    let x := fit (W * m) (port xs 0)
    [(List.range W).flatMap fun i =>
      ((x.drop ((i + W - e % W) % W * m)).take m).map (· % 2 ^ w)]

/-- `InBox⟨n, N, K, B, C⟩`: whether every coefficient of the `n` ring elements is in the small
key box (`inBoxCoef`). -/
def InBox : IR where
  name := "InBox"
  params := ["n", "N", "K", "B", "C"]
  inputs := [pt "x" (.mul "n" "N") "K"]
  outputs := [pt "ok" 1 1]
  meaning ps xs _ :=
    let n := par ps 0; let N := par ps 1; let K := par ps 2
    [[(((fit (n * N) (port xs 0)).all fun c =>
      inBoxCoef K (par ps 3) (par ps 4) (c : ZMod (modQ K)))).toNat]]

/-- `Mask⟨n, w⟩`: `x` if `c ≠ 0`, else zeros. -/
def Mask : IR where
  name := "Mask"
  params := ["n", "w"]
  inputs := [pt "c" 1 1, pt "x" "n" "w"]
  outputs := [pt "y" "n" "w"]
  meaning ps xs _ :=
    let n := par ps 0; let w := par ps 1
    [if elem xs 0 = 0 then zeros n else (fit n (port xs 1)).map (· % 2 ^ w)]

/-! ### Samplers -/

/-- `SampleU⟨n, N, K⟩`: `n` ring elements with coefficients `uCoef` of `K` coins each. -/
def SampleU : IR where
  name := "SampleU"
  params := ["n", "N", "K"]
  inputs := []
  outputs := [pt "x" (.mul "n" "N") "K"]
  rand := .mul (.mul "n" "N") "K"
  meaning ps _ cs :=
    let n := par ps 0; let N := par ps 1; let K := par ps 2
    [sampleCoefs N K n K (uCoef K) cs]

/-- `SampleBit⟨n, N, K⟩`: `n` constant ring elements `0` or `1`, one coin each. -/
def SampleBit : IR where
  name := "SampleBit"
  params := ["n", "N", "K"]
  inputs := []
  outputs := [pt "x" (.mul "n" "N") "K"]
  rand := "n"
  meaning ps _ cs :=
    let n := par ps 0; let N := par ps 1; let K := par ps 2
    [rlist N K n fun r => bitVal (Samplers.bit cs r)]

/-- `SampleCBD⟨n, N, K, eta⟩`: coefficients `cbdCoef` of `2 eta` coins each. -/
def SampleCBD : IR where
  name := "SampleCBD"
  params := ["n", "N", "K", "eta"]
  inputs := []
  outputs := [pt "x" (.mul "n" "N") "K"]
  rand := .mul (.mul "n" "N") (.mul 2 "eta")
  meaning ps _ cs :=
    let n := par ps 0; let N := par ps 1; let K := par ps 2; let η := par ps 3
    [sampleCoefs N K n (2 * η) (cbdCoef K η) cs]

/-- `SampleFlood⟨n, N, K, B⟩`: coefficients `floodCoef` of `B` coins each. -/
def SampleFlood : IR where
  name := "SampleFlood"
  params := ["n", "N", "K", "B"]
  inputs := []
  outputs := [pt "x" (.mul "n" "N") "K"]
  rand := .mul (.mul "n" "N") "B"
  meaning ps _ cs :=
    let n := par ps 0; let N := par ps 1; let K := par ps 2; let B := par ps 3
    [sampleCoefs N K n B (floodCoef K B) cs]

/-- `SampleBox⟨n, N, K, B⟩`: coefficients `boxCoef` of `B` coins each. -/
def SampleBox : IR where
  name := "SampleBox"
  params := ["n", "N", "K", "B"]
  inputs := []
  outputs := [pt "x" (.mul "n" "N") "K"]
  rand := .mul (.mul "n" "N") "B"
  meaning ps _ cs :=
    let n := par ps 0; let N := par ps 1; let K := par ps 2; let B := par ps 3
    [sampleCoefs N K n B (boxCoef K B) cs]

/-! ### Tuples, tables and words -/

/-- The framed word at the start of a bit string and the rest (`Turing.MultiTapeTM.frame`: `1 b`
per bit, then `0`); `none` if the string ends first. -/
def unframe? : List Bool → Option (List Bool × List Bool)
  | true :: b :: rest => (unframe? rest).map fun r => (b :: r.1, r.2)
  | false :: rest => some ([], rest)
  | _ => none

/-- The framed words of a bit string, with `fuel` rounds. -/
def parseTupleF : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, w@(_ :: _) => match unframe? w with
    | some r => (parseTupleF n r.2).map (r.1 :: ·)
    | none => none

/-- The words of a tuple `encodeTuple ws` (`none` if the string is not such a tuple). -/
def parseTuple (w : List Bool) : Option (List (List Bool)) := parseTupleF w.length w

/-- The field `j` of a word that is a tuple of `n` words, if its length is at most `M` (exactly
`M` when `x = 1`). -/
def field? (n j M x : ℕ) (w : List Bool) : Option (List Bool) :=
  match parseTuple w with
  | some fs =>
    if fs.length = n ∧ j < n ∧ (if x = 1 then (fs.getD j []).length = M else (fs.getD j []).length ≤ M)
    then some (fs.getD j []) else none
  | none => none

/-- `Field⟨L, Wl, n, j, M, x⟩`: for the word held in the first `l` of `L` bits, `field? n j M x`:
its bits (padded to `M`), its length (modulo `2^Wl`) and `ok = 1`; zeros if there is none. -/
def Field : IR where
  name := "Field"
  params := ["L", "Wl", "n", "j", "M", "x"]
  inputs := [pt "w" "L" 1, pt "l" 1 "Wl"]
  outputs := [pt "y" "M" 1, pt "k" 1 "Wl", pt "ok" 1 1]
  meaning ps xs _ :=
    let L := par ps 0; let Wl := par ps 1; let M := par ps 4
    let w := (natsToBits (fit L (port xs 0))).take (elem xs 1)
    match field? (par ps 2) (par ps 3) M (par ps 5) w with
    | some f => [fit M (bitsToNats f), [f.length % 2 ^ Wl], [1]]
    | none => [zeros M, [0], [0]]

/-- The outputs of `TableParse` on a word `w`, for `S` states and `T` steps. -/
def tableParse (S b T : ℕ) (w : List Bool) : List (List ℕ) :=
  let bad := [[0], zeros (T * 2 ^ b), zeros T]
  if hS : 0 < S then
    match T with
    | 0 => bad
    | t + 1 =>
      let F := Growing.decodeLayerTable hS t w
      [[(decide (Growing.layerTableWord hS F = w)).toNat],
        (List.range (t + 1)).flatMap fun i =>
          (List.range (2 ^ b)).map fun u => Growing.tableEntry hS F i u % 2 ^ b,
        (List.range (t + 1)).map fun i => if i = t then 1 else 0]
  else bad

/-- `TableParse⟨S, b, T, M, Wl⟩`: for the word in the first `l` of `M` bits and `T = t + 1`
steps, whether it is the table word of a program of `S` states (`ok`), the tables
`tab_{i W + u} = L_i(u)` (`W = 2^b`, the next state for `i < t`, the output bit for `i = t`) and
the mode of each step (`1` at the last one). For `T = 0` or `S = 0`, `ok = 0`. -/
def TableParse : IR where
  name := "TableParse"
  params := ["S", "b", "T", "M", "Wl"]
  inputs := [pt "w" "M" 1, pt "l" 1 "Wl"]
  outputs := [pt "ok" 1 1, pt "tab" (.mul "T" (.pow2 "b")) "b", pt "mode" "T" 1]
  meaning ps xs _ :=
    let M := par ps 3
    tableParse (par ps 0) (par ps 1) (par ps 2) ((natsToBits (fit M (port xs 0))).take (elem xs 1))

/-- `Pack⟨n, w⟩`: `n` words of `w` bits from `n w` bits. -/
def Pack : IR where
  name := "Pack"
  params := ["n", "w"]
  inputs := [pt "x" (.mul "n" "w") 1]
  outputs := [pt "y" "n" "w"]
  meaning ps xs _ := [chunks (par ps 0) (par ps 1) (natsToBits (port xs 0))]

/-- `Unpack⟨n, w⟩`: the `n w` bits of `n` words of `w` bits. -/
def Unpack : IR where
  name := "Unpack"
  params := ["n", "w"]
  inputs := [pt "y" "n" "w"]
  outputs := [pt "x" (.mul "n" "w") 1]
  meaning ps xs _ := [fit (par ps 0 * par ps 1) (bitsToNats (unchunk (par ps 1) (port xs 0)))]

/-- The framing of a bit string (`Turing.MultiTapeTM.frame`): each bit preceded by `1`, then
`0`. -/
def frameBits (bs : List Bool) : List Bool := bs.flatMap (fun b => [true, b]) ++ [false]

/-- `Frame⟨n⟩`: the framing of `n` bits, `2 n + 1` bits. -/
def Frame : IR where
  name := "Frame"
  params := ["n"]
  inputs := [pt "x" "n" 1]
  outputs := [pt "y" (.add (.mul 2 "n") 1) 1]
  meaning ps xs _ := [bitsToNats (frameBits (natsToBits (fit (par ps 0) (port xs 0))))]

/-- `Const⟨w, c⟩`: the constant `c mod 2^w`. -/
def Const : IR where
  name := "Const"
  params := ["w", "c"]
  inputs := []
  outputs := [pt "y" 1 "w"]
  meaning ps _ _ := [[par ps 1 % 2 ^ par ps 0]]

end AdvancedEncryption.ExpLUT.Arch
