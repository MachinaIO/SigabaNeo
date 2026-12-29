import SigabaNeoStd.Circuit.WordImpl
import SigabaNeoDSL.Syntax.Circuit

/-!
# The BGV polynomial product, two ways

The product in `R_q = Z_q[X]/(X^N + 1)` used by BGV, written as two implementation circuits over
the same word Components (`SigabaNeoStd.Circuit.WordComponent`) and their implementations
(`SigabaNeoStd.Circuit.WordImpl`), to check that the metrics separate them
(`docs/CIRCUIT.md`, step 6 of the plan).

* `schoolbook`: `N` sequential rounds of `N` parallel multiply-adds into a buffer of `2N`
  coefficients, then a parallel negacyclic fold.
* `ntt`: twist by powers of a `2N`-th root `ψ`, a constant-geometry NTT of `log₂ N` rounds of
  `N / 2` parallel butterflies (every index is affine in the loop variables), a pointwise product,
  the inverse NTT and the untwist by `ψ^{-j} N^{-1}`. The twiddle tables are inputs, laid out
  round by round within each butterfly position (`tw_{p (L + 1) + s}`), so a round moves the
  heads by one word.

Sizes: `L = ⌈log₂ κ⌉`, `N = 2^{L+1}`, `H = 2^L = N / 2` and words of `w = 2L + 8` bits, so
`N = Θ(κ)` and `w = Θ(log κ)`. The orders of the metrics, computed and checked below:

| | `W` | `L` | `S` |
| --- | --- | --- | --- |
| `schoolbook` | `Θ(κ² log² κ)` | `Θ(κ log² κ)` | `Θ(log² κ)` |
| `ntt` | `Θ(κ log³ κ)` | `Θ(log³ κ)` | `Θ(log² κ)` |
-/

namespace SigabaNeo.Circuit.Examples.PolyMul

open Word

def schoolbook : Implementation := circuit "PolyMul (schoolbook)"
  sizes
    L := ⌈log₂ κ⌉
    N := 2 ^ (L + 1)
    H := 2 ^ L
    w := 2 * L + 8
  buffers
    a b c : N × w
    q : w
    acc : 2 * N × w
  algorithm Mul (a b q) → (c)
    loop i < N
      parallel j < N
        acc[i + j] ← MulAddMod.columns⟨w⟩(acc[i + j], a[i], b[j], q)
    parallel k < N
      c[k] ← SubMod.columns⟨w⟩(acc[k], acc[N + k], q)

/- `NTT` runs one constant-geometry forward round per `s`:
`T_{2p}, T_{2p+1} ← GS(X_p, X_{p+H}, tw)`. `INTT` runs the inverse rounds:
`T_p, T_{p+H} ← CT(X_{2p}, X_{2p+1}, itw)`. -/
def ntt : Implementation := circuit "PolyMul (NTT)"
  sizes
    L := ⌈log₂ κ⌉
    N := 2 ^ (L + 1)
    H := 2 ^ L
    w := 2 * L + 8
  buffers
    a b c psi psiInv A B C T : N × w
    q : w
    tw itw : (L + 1) * H × w
  subcircuit NTT (X T tw)
    loop s < L + 1
      parallel p < H
        T[2 * p], T[2 * p + 1] ← ButterflyGS.columns⟨w⟩(X[p], X[H + p], tw[p * (L + 1) + s], q)
      parallel p < N
        X[p] ← T[p]
  subcircuit INTT (X T itw)
    loop s < L + 1
      parallel p < H
        T[p], T[H + p] ← ButterflyCT.columns⟨w⟩(X[2 * p], X[2 * p + 1], itw[p * (L + 1) + s], q)
      parallel p < N
        X[p] ← T[p]
  algorithm Mul (a b q psi psiInv tw itw) → (c)
    parallel j < N
      A[j] ← MulMod.columns⟨w⟩(a[j], psi[j], q)
    parallel j < N
      B[j] ← MulMod.columns⟨w⟩(b[j], psi[j], q)
    NTT(A, T, tw)
    NTT(B, T, tw)
    parallel j < N
      C[j] ← MulMod.columns⟨w⟩(A[j], B[j], q)
    INTT(C, T, itw)
    parallel j < N
      c[j] ← MulMod.columns⟨w⟩(C[j], psiInv[j], q)

/-! ### Checks -/

example : schoolbook.Valid := by decide
example : ntt.Valid := by decide

/-- The orders of `(W, L, S)` of the only algorithm. -/
def orders (impl : Implementation) : List (Option Rate) :=
  match impl.report with
  | [(_, _, o)] => [o.work, o.latency, o.componentSum]
  | _ => []

example : orders schoolbook = [some ⟨2, 2⟩, some ⟨1, 2⟩, some ⟨0, 2⟩] := by decide
example : orders ntt = [some ⟨1, 3⟩, some ⟨0, 3⟩, some ⟨0, 2⟩] := by decide

/-! ### Test vectors

Tables for `κ`, with `L = ⌈log₂ κ⌉`, `N = 2^{L+1}` and a prime `q ≡ 1 (mod 2N)`: `ψ` is a
primitive `2N`-th root of unity and `ω = ψ²`. -/

def powMod (b e q : ℕ) : ℕ := (List.range e).foldl (fun acc _ => acc * b % q) 1

/-- The inputs `q, ψ^j, ψ^{-j} N^{-1}, tw, itw` of `ntt` at `κ`, from `q` and `ψ`. -/
def tables (κ q psi : ℕ) : List (Array ℕ) :=
  let L := Nat.clog 2 κ
  let N := 2 ^ (L + 1)
  let H := 2 ^ L
  let inv := fun x => powMod x (q - 2) q
  let om := psi * psi % q
  let tw := (List.range ((L + 1) * H)).map fun k =>
    let p := k / (L + 1); let s := k % (L + 1)
    powMod om (2 ^ s * (p / 2 ^ s)) q
  let itw := (List.range ((L + 1) * H)).map fun k =>
    let p := k / (L + 1); let s := L - k % (L + 1)
    inv (powMod om (2 ^ s * (p / 2 ^ s)) q)
  [#[q], ((List.range N).map fun j => powMod psi j q).toArray,
    ((List.range N).map fun j => powMod (inv psi) j q * inv N % q).toArray,
    tw.toArray, itw.toArray]

/-- The negacyclic product by its definition, as a reference. -/
def reference (q : ℕ) (a b : List ℕ) : List ℕ :=
  let N := a.length
  (List.range N).map fun k =>
    (((List.range N).map fun i =>
      if i ≤ k then ((a[i]! * b[k - i]! : ℕ) : ℤ) else -((a[i]! * b[N + k - i]! : ℕ) : ℤ)).sum % q).toNat

def runSchoolbook (κ q : ℕ) (a b : List ℕ) : Option (List (Array ℕ)) :=
  schoolbook.runWith κ (fun _ _ _ => failure) "Mul" [a.toArray, b.toArray, #[q]] []

def runNtt (κ q psi : ℕ) (a b : List ℕ) : Option (List (Array ℕ)) :=
  ntt.runWith κ (fun _ _ _ => failure) "Mul" ([a.toArray, b.toArray] ++ tables κ q psi) []

end SigabaNeo.Circuit.Examples.PolyMul
