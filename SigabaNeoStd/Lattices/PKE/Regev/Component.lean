import SigabaNeoStd.Circuit.Ops

/-!
# Regev operations

The scheme uses the following Components alongside the reusable bit-string and port operations
from `SigabaNeoStd.Circuit.Ops`. Matrices are row-major and arithmetic is modulo `2 ^ w`.

| Component | params | inputs | outputs | rand |
| --- | --- | --- | --- | --- |
| `CBD` | `n w eta` | — | `e : n × w`, `e_k = #a - #b mod 2^w` | `2 eta n` |
| `MatVec` | `m n w` | `A : m n × w`, `s : n × w`, `e : m × w` | `b = A s + e : m × w` | 0 |
| `TMatVec` | `m n w` | `A : m n × w`, `r : m × 1` | `u = Aᵀ r : n × w` | 0 |
| `MaskDot` | `m w` | `b : m × w`, `r : m × 1`, `μ : 1 × 1` | `v = ⟨b, r⟩ + μ ⌊2^w / 2⌋ : 1 × w` | 0 |
| `Decrypt` | `n w` | `s, u : n × w`, `v : 1 × w` | `μ : 1 × 1`, bit `w - 1` of `v - ⟨s, u⟩ + ⌊2^w/4⌋` | 0 |
| `DecodeLR` | `L W` | `q : L × 1`, `k : 1 × W`, `used, b : 1 × 1` | `ok, μ, used' : 1 × 1` | 0 |
| `ParseSample` | `m n K N W` | `x : N × 1`, `l : 1 × W` | `A : m n × K`, `b : m × K` | 0 |
-/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit

/-! ### Arithmetic and sampling -/

/-- The number of ones. -/
def ones (bs : List Bool) : ℕ := bs.count true

/-- A centered binomial sample from `2 η` coins: the ones among the first `η` minus the ones among
the last `η`, modulo `2^w`. -/
def cbdValue (w η : ℕ) (bs : List Bool) : ℕ :=
  (((ones (bs.take η) : ℤ) - ones ((bs.drop η).take η)) % (2 ^ w : ℤ)).toNat

/-- `CBD⟨n, w, eta⟩`: `n` centered binomial samples of parameter `eta`, modulo `2^w`; sample `k`
uses coins `2 eta k … 2 eta k + 2 eta - 1`. -/
def CBD : Component where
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
def MatVec : Component where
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
def TMatVec : Component where
  name := "TMatVec"
  params := ["m", "n", "w"]
  inputs := [pt "A" (.mul "m" "n") "w", pt "r" "m" 1]
  outputs := [pt "u" "n" "w"]
  meaning ps xs _ :=
    let m := par ps 0; let n := par ps 1; let w := par ps 2
    let A := port xs 0; let r := port xs 1
    [(List.range n).map fun j => (sumRange m fun i => r.getD i 0 * A.getD (i * n + j) 0) % 2 ^ w]

/-- `MaskDot⟨m, w⟩`: `v = Σ_i r_i b_i + μ ⌊2^w / 2⌋ mod 2^w`, for bits `r_i` and `μ`. -/
def MaskDot : Component where
  name := "MaskDot"
  params := ["m", "w"]
  inputs := [pt "b" "m" "w", pt "r" "m" 1, pt "mu" 1 1]
  outputs := [pt "v" 1 "w"]
  meaning ps xs _ :=
    let m := par ps 0; let w := par ps 1
    let b := port xs 0; let r := port xs 1; let μ := elem xs 2
    [[(sumRange m (fun i => r.getD i 0 * b.getD i 0) + μ * (2 ^ w / 2)) % 2 ^ w]]

/-- `Decrypt⟨n, w⟩`: bit `w - 1` of `v - Σ_j s_j u_j + ⌊2^w / 4⌋ mod 2^w`. -/
def Decrypt : Component where
  name := "Decrypt"
  params := ["n", "w"]
  inputs := [pt "s" "n" "w", pt "u" "n" "w", pt "v" 1 "w"]
  outputs := [pt "mu" 1 1]
  meaning ps xs _ :=
    let n := par ps 0; let w := par ps 1
    let s := port xs 0; let u := port xs 1; let v := elem xs 2
    let d := sumRange n (fun j => s.getD j 0 * u.getD j 0) % 2 ^ w
    [[((v + (2 ^ w - d) + 2 ^ w / 4) % 2 ^ w).testBit (w - 1) |>.toNat]]

/-- The left-or-right query `encodeTuple [[x], [y]]`: `1 x 0 1 y 0`. -/
def lrWord (x y : Bool) : List Bool := [true, x, false, true, y, false]

/-- The pair of bits a word encodes as a left-or-right query, if any. -/
def decodeLR (q : List Bool) : Option (Bool × Bool) :=
  match q with
  | [true, x, false, true, y, false] => some (x, y)
  | _ => none

/-- `DecodeLR⟨L, W⟩`: whether the query (the first `k` of `L` bits) is a left-or-right query
`(x, y)` while `used = 0`; then `μ = if b then y else x`; and the new `used`. -/
def DecodeLR : Component where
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
def ParseSample : Component where
  name := "ParseSample"
  params := ["m", "n", "K", "N", "W"]
  inputs := [pt "x" "N" 1, pt "l" 1 "W"]
  outputs := [pt "A" (.mul "m" "n") "K", pt "b" "m" "K"]
  meaning ps xs _ :=
    let m := par ps 0; let n := par ps 1; let K := par ps 2; let N := par ps 3
    let r := parseSample m n K ((natsToBits (fit N (port xs 0))).take (elem xs 1))
    [r.1, r.2]

end SigabaNeo.Lattices.PKE.Regev
