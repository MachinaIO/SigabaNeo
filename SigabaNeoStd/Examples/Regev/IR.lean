import SigabaNeo.Trusted.Program

/-!
# The IRs of the Regev graphs

Every IR that the Regev implementation graphs (key generation, encryption, decryption) and the
IND-CPA reduction call. Each `require` is `true` (every IR is total) and each `meaning` is a
plain Lean function, so that the implementations (`SigabaNeoStd.Examples.Regev.Impl`) can be
checked against them directly.

**Conventions.** These follow `SigabaNeo.Trusted.Graph.IR`. Parameters come first, in the order
of `params`, then one word per input port. A port of `count` elements of `width` bits is one word
of `count * width` bits, the elements in order, each element big-endian (most significant bit
first, `IR.bitsBE`). A port of width `1` therefore holds a bit string, one bit per element, in
order. Outputs use the same layout. Arithmetic is modulo `2 ^ w` for the word width `w`.
Matrices are row-major: entry `(i, j)` of an `m × n` matrix is element `i * n + j`.

Random bits are consumed in order: the first coin is the most significant bit of the first
element, and so on (see `chunks`).

| IR | params | inputs | outputs | rand |
| --- | --- | --- | --- | --- |
| `Uniform` | `n w` | — | `x : n × w`, words read from the coins | `n w` |
| `CBD` | `n w eta` | — | `e : n × w`, `e_k = #a - #b mod 2^w` | `2 eta n` |
| `MatVec` | `m n w` | `A : m n × w`, `s : n × w`, `e : m × w` | `b = A s + e : m × w` | 0 |
| `TMatVec` | `m n w` | `A : m n × w`, `r : m × 1` | `u = Aᵀ r : n × w` | 0 |
| `MaskDot` | `m w` | `b : m × w`, `r : m × 1`, `μ : 1 × 1` | `v = ⟨b, r⟩ + μ ⌊2^w / 2⌋ : 1 × w` | 0 |
| `Decrypt` | `n w` | `s, u : n × w`, `v : 1 × w` | `μ : 1 × 1`, bit `w - 1` of `v - ⟨s, u⟩ + ⌊2^w/4⌋` | 0 |
| `Pack` | `n w` | `x : n w × 1` | `y : n × w`, `y_k` = bits `k w … k w + w - 1` of `x` | 0 |
| `Unpack` | `n w` | `y : n × w` | `x : n w × 1`, the inverse of `Pack` | 0 |
| `Frame` | `n` | `x : n × 1` | `y : 2 n + 1 × 1`, `1 x₀ 1 x₁ … 1 x_{n-1} 0` | 0 |
| `Const` | `w c` | — | `y : 1 × w`, `c mod 2^w` | 0 |
| `PortRead` | `c w h L W` | `x : c × w`, `l : h × W` | `y : L × 1`, `k : 1 × W` | 0 |
| `PortWrite` | `c w L W` | `y : L × 1`, `k : 1 × W` | `x : c × w`, `l : 1 × W` | 0 |
| `DecodeLR` | `L W` | `q : L × 1`, `k : 1 × W`, `used, b : 1 × 1` | `ok, μ, used' : 1 × 1` | 0 |
| `ParseSample` | `m n K N W` | `x : N × 1`, `l : 1 × W` | `A : m n × K`, `b : m × K` | 0 |

A *word port* (`PortRead`, `PortWrite`) is how a program exchanges bit strings
(`SigabaNeo.Program.wordIn`, `SigabaNeo.Program.wordOf`): the bit string held in `y : L × 1`
with its length `k`. `PortRead` turns the elements of a region of `c` elements of `w` bits, cut
at the length `l` when `h = 1`, into such a bit string; `PortWrite` does the converse, exactly as
`Program.wordIn` fills the first region of a port, and also gives the length to write in the
other regions.
-/

-- CHANGELOG
-- * Added `ParseSample` (decoding of the LWE instance word, for the reduction). No existing IR
--   changed.
-- * Removed `ROQuery`, `ROSet` and their table helpers: the reduction keeps the random-oracle table
--   in its own buffers, scanned by graph loops over the IRs of `ReductionIR`.

namespace SigabaNeo.Examples.Regev

open SigabaNeo.Graph

/-! ### Helpers -/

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

/-- `x`, or `n` elements cut and padded with zeros. -/
def fit (n : ℕ) (xs : List ℕ) : List ℕ := (xs ++ List.replicate n 0).take n

/-- A port of `count` elements of width `width`. -/
def pt (name : String) (count width : Size) : Port := { name, count, width }

/-! ### Arithmetic and sampling -/

/-- The number of ones. -/
def ones (bs : List Bool) : ℕ := bs.count true

/-- A centered binomial sample from `2 η` coins: the ones among the first `η` minus the ones among
the last `η`, modulo `2^w`. -/
def cbdValue (w η : ℕ) (bs : List Bool) : ℕ :=
  (((ones (bs.take η) : ℤ) - ones ((bs.drop η).take η)) % (2 ^ w : ℤ)).toNat

/-- `Uniform⟨n, w⟩`: `n` uniform words of `w` bits. -/
def Uniform : IR where
  name := "Uniform"
  params := ["n", "w"]
  inputs := []
  outputs := [pt "x" "n" "w"]
  rand := .mul "n" "w"
  meaning ps _ cs := [chunks (par ps 0) (par ps 1) cs]

/-- `CBD⟨n, w, eta⟩`: `n` centered binomial samples of parameter `eta`, modulo `2^w`; sample `k`
uses coins `2 eta k … 2 eta k + 2 eta - 1`. -/
def CBD : IR where
  name := "CBD"
  params := ["n", "w", "eta"]
  inputs := []
  outputs := [pt "e" "n" "w"]
  rand := .mul "n" (.add "eta" "eta")
  meaning ps _ cs :=
    let n := par ps 0; let w := par ps 1; let η := par ps 2
    [(List.range n).map fun k => cbdValue w η ((cs.drop (k * (η + η))).take (η + η))]

/-- `Σ_k f k` over `k < n`. -/
def sumRange (n : ℕ) (f : ℕ → ℕ) : ℕ := ((List.range n).map f).sum

/-- `MatVec⟨m, n, w⟩`: `b_i = e_i + Σ_j A_{ij} s_j mod 2^w`. -/
def MatVec : IR where
  name := "MatVec"
  params := ["m", "n", "w"]
  inputs := [pt "A" (.mul "m" "n") "w", pt "s" "n" "w", pt "e" "m" "w"]
  outputs := [pt "b" "m" "w"]
  meaning ps xs _ :=
    let m := par ps 0; let n := par ps 1; let w := par ps 2
    let A := port xs 0; let s := port xs 1; let e := port xs 2
    [(List.range m).map fun i =>
      (e.getD i 0 + sumRange n fun j => A.getD (i * n + j) 0 * s.getD j 0) % 2 ^ w]

/-- `TMatVec⟨m, n, w⟩`: `u_j = Σ_i r_i A_{ij} mod 2^w`, for bits `r_i`. -/
def TMatVec : IR where
  name := "TMatVec"
  params := ["m", "n", "w"]
  inputs := [pt "A" (.mul "m" "n") "w", pt "r" "m" 1]
  outputs := [pt "u" "n" "w"]
  meaning ps xs _ :=
    let m := par ps 0; let n := par ps 1; let w := par ps 2
    let A := port xs 0; let r := port xs 1
    [(List.range n).map fun j => (sumRange m fun i => r.getD i 0 * A.getD (i * n + j) 0) % 2 ^ w]

/-- `MaskDot⟨m, w⟩`: `v = Σ_i r_i b_i + μ ⌊2^w / 2⌋ mod 2^w`, for bits `r_i` and `μ`. -/
def MaskDot : IR where
  name := "MaskDot"
  params := ["m", "w"]
  inputs := [pt "b" "m" "w", pt "r" "m" 1, pt "mu" 1 1]
  outputs := [pt "v" 1 "w"]
  meaning ps xs _ :=
    let m := par ps 0; let w := par ps 1
    let b := port xs 0; let r := port xs 1; let μ := elem xs 2
    [[(sumRange m (fun i => r.getD i 0 * b.getD i 0) + μ * (2 ^ w / 2)) % 2 ^ w]]

/-- `Decrypt⟨n, w⟩`: bit `w - 1` of `v - Σ_j s_j u_j + ⌊2^w / 4⌋ mod 2^w`. -/
def Decrypt : IR where
  name := "Decrypt"
  params := ["n", "w"]
  inputs := [pt "s" "n" "w", pt "u" "n" "w", pt "v" 1 "w"]
  outputs := [pt "mu" 1 1]
  meaning ps xs _ :=
    let n := par ps 0; let w := par ps 1
    let s := port xs 0; let u := port xs 1; let v := elem xs 2
    let d := sumRange n (fun j => s.getD j 0 * u.getD j 0) % 2 ^ w
    [[((v + (2 ^ w - d) + 2 ^ w / 4) % 2 ^ w).testBit (w - 1) |>.toNat]]

/-! ### Bit strings -/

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

/-! ### Word ports (for running a program inside a graph) -/

/-- The bit string of a port region: the bits of its `w`-bit elements, cut at `l` when the port
has a length (`h = 1`). This is `Program.wordOf`. -/
def portWord (w h : ℕ) (x : List ℕ) (l : ℕ) : List Bool :=
  let bs := unchunk w x
  if h = 0 then bs else bs.take l

/-- `PortRead⟨c, w, h, L, W⟩`: the bit string of a region of `c` elements of `w` bits, cut at the
length `l` when `h = 1` (then `l` is the only element of the second input; for `h = 0` that port
is empty); as `L` bits (cut and padded with zeros) and its length `k` (modulo `2^W`). -/
def PortRead : IR where
  name := "PortRead"
  params := ["c", "w", "h", "L", "W"]
  inputs := [pt "x" "c" "w", pt "l" "h" "W"]
  outputs := [pt "y" "L" 1, pt "k" 1 "W"]
  meaning ps xs _ :=
    let c := par ps 0; let w := par ps 1; let h := par ps 2; let L := par ps 3; let W := par ps 4
    let bs := portWord w h (fit c (port xs 0)) (elem xs 1)
    [fit L (bitsToNats bs), [bs.length % 2 ^ W]]

/-- `PortWrite⟨c, w, L, W⟩`: the first region of `Program.wordIn` for a region of `c` elements of
`w` bits, from the first `k` of `L` bits; and the length `min k (c w)` written in the other
regions (modulo `2^W`). -/
def PortWrite : IR where
  name := "PortWrite"
  params := ["c", "w", "L", "W"]
  inputs := [pt "y" "L" 1, pt "k" 1 "W"]
  outputs := [pt "x" "c" "w", pt "l" 1 "W"]
  meaning ps xs _ :=
    let c := par ps 0; let w := par ps 1; let L := par ps 2; let W := par ps 3
    let bs := (natsToBits (fit L (port xs 0))).take (elem xs 1)
    [chunks c w bs, [min bs.length (c * w) % 2 ^ W]]

/-! ### Lazily sampled random functions -/

/-- A query word: the first `k` of `L` bits. -/
def queryWord (L : ℕ) (q : List ℕ) (k : ℕ) : List Bool := (natsToBits (fit L q)).take k

/-- The left-or-right query `encodeTuple [[x], [y]]`: `1 x 0 1 y 0`. -/
def lrWord (x y : Bool) : List Bool := [true, x, false, true, y, false]

/-- The pair of bits a word encodes as a left-or-right query, if any. -/
def decodeLR (q : List Bool) : Option (Bool × Bool) :=
  match q with
  | [true, x, false, true, y, false] => some (x, y)
  | _ => none

/-- `DecodeLR⟨L, W⟩`: whether the query (the first `k` of `L` bits) is a left-or-right query
`(x, y)` while `used = 0`; then `μ = if b then y else x`; and the new `used`. -/
def DecodeLR : IR where
  name := "DecodeLR"
  params := ["L", "W"]
  inputs := [pt "q" "L" 1, pt "k" 1 "W", pt "used" 1 1, pt "b" 1 1]
  outputs := [pt "ok" 1 1, pt "mu" 1 1, pt "used'" 1 1]
  meaning ps xs _ :=
    let L := par ps 0
    let q := queryWord L (port xs 0) (elem xs 1)
    let used := elem xs 2 != 0; let b := elem xs 3 != 0
    match decodeLR q, used with
    | some (x, y), false => [[1], [(if b then y else x).toNat], [1]]
    | _, _ => [[0], [0], [used.toNat]]

/-! ### Decoding an LWE instance -/

/-- The framed word at the start of a bit string and the rest (`Turing.MultiTapeTM.frame`:
`1 b` per bit, then `0`). A string that ends before the closing `0` gives what was read. -/
def unframeW : List Bool → List Bool × List Bool
  | true :: b :: rest => let r := unframeW rest; (b :: r.1, r.2)
  | false :: rest => ([], rest)
  | _ => ([], [])

/-- The first `n` framed words of a bit string. -/
def unframeN : ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | n + 1, bs => let r := unframeW bs; r.1 :: unframeN n r.2

/-- A number from its bits, least significant first (`Nat.bits`, `encNat`). -/
def ofBitsLE (bs : List Bool) : ℕ := bs.foldr (fun b acc => b.toNat + 2 * acc) 0

/-- The LWE pair encoded by `Crypto.ModuleLWE.encodeSample` at ring degree `1` (the framed
row-major matrix of framed entries, then the framed entries of `b`, each entry in binary, least
significant bit first), entries modulo `2^K`. -/
def parseSample (m n K : ℕ) (w : List Bool) : List ℕ × List ℕ :=
  let r := unframeW w
  let rowsW := unframeN m r.1
  ((List.range (m * n)).map fun k =>
      ofBitsLE ((unframeN n (rowsW.getD (k / n) [])).getD (k % n) []) % 2 ^ K,
    (unframeN m r.2).map fun e => ofBitsLE e % 2 ^ K)

/-- `ParseSample⟨m, n, K, N, W⟩`: the `m × n` matrix `A` and the vector `b` of the LWE instance
word held in the first `l` of `N` bits (see `parseSample`). -/
def ParseSample : IR where
  name := "ParseSample"
  params := ["m", "n", "K", "N", "W"]
  inputs := [pt "x" "N" 1, pt "l" 1 "W"]
  outputs := [pt "A" (.mul "m" "n") "K", pt "b" "m" "K"]
  meaning ps xs _ :=
    let m := par ps 0; let n := par ps 1; let K := par ps 2; let N := par ps 3
    let r := parseSample m n K ((natsToBits (fit N (port xs 0))).take (elem xs 1))
    [r.1, r.2]

end SigabaNeo.Examples.Regev
