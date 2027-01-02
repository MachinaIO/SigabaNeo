import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import SigabaNeoStd.Circuit.Ops

/-! # Row-major matrix operations and LWE samples modulo `2 ^ w` -/

namespace SigabaNeo.Circuit.PowerOfTwo

open SigabaNeo.Circuit SigabaNeo.Circuit.Ops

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

theorem sumRange_eq (n : ℕ) (f : ℕ → ℕ) : sumRange n f = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRange, List.range_succ, List.map_append, List.sum_append, ← sumRange, ih,
      Finset.sum_range_succ]; simp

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

end SigabaNeo.Circuit.PowerOfTwo
