import SigabaNeoStd.Lattices.PKE.Regev.Impl
import SigabaNeoDSL.Syntax.Circuit

/-!
# The Regev implementation circuit

One-bit Regev encryption with the public matrix expanded from a seed by the random oracle, as an
implementation circuit over the shared word and power-of-two operations, with the Regev message mask
and decryption rule.

Sizes: the dimension `d = (κ + 1)³`, the word width `K = 20 + 6 ⌈log₂ (κ + 2)⌉` (the modulus is
`2^K`), the number of samples `m = (d + 1) K + κ + 8` and the noise parameter `η = κ + 1`
(`SigabaNeoStd.Lattices.PKE.BitPKE.Parameters`). A seed has `κ` bits.

**Words.** Every algorithm receives the tuple `encodeTuple (input :: args)`, the framed words one
after another, and returns `encodeTuple outs` (`SigabaNeo.Impl.run`); all words have fixed lengths,
so the circuit reads and writes the framing at fixed positions.

* public key `pk` (`P = κ + m K` bits): the seed, then `b = A s + e` (`m` words of `K` bits);
* secret key `sk` (`S = d K` bits): `s` (`d` words);
* ciphertext `ct` (`C = d K + K` bits): `u = Aᵀ r` (`d` words), then `v = ⟨b, r⟩ + μ 2^{K-1}`.

Words are big-endian. The answer of the random oracle to the seed, `m d K` bits, is read as the
`m × d` matrix `A`, row-major, one word of `K` bits per entry.
-/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.PowerOfTwo

open SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit

mutual
/-- Name the oracle nodes `"0"`: the circuit syntax only takes identifiers as oracle names, so the
circuit below writes `RO` and this renames it to the channel of the random oracle's `Hash`. -/
def nameOracle (o : String) : Node → Node
  | .oracle o' ins outs => .oracle (if o' = "RO" then o else o') ins outs
  | .seq ns => .seq (nameOracleAll o ns)
  | .parallel i n b => .parallel i n (nameOracle o b)
  | .loop i n b => .loop i n (nameOracle o b)
  | .until i m s b => .until i m s (nameOracle o b)
  | n => n

def nameOracleAll (o : String) : List Node → List Node
  | [] => []
  | n :: ns => nameOracle o n :: nameOracleAll o ns
end

def regevRaw : Implementation := circuit "Regev"
  sizes
    d := (κ + 1) * (κ + 1) * (κ + 1)
    K := 20 + 6 * ⌈log₂ (κ + 2)⌉
    m := (d + 1) * K + κ + 8
    eta := κ + 1
    P := κ + m * K
    S := d * K
    C := d * K + K
  buffers
    gin : 2 * κ + 1 × 1
    ein : 2 * κ + 2 * P + 5 × 1
    din : 2 * κ + 2 * S + 2 * C + 3 × 1
    kout : 2 * P + 2 * S + 2 × 1
    eout : 2 * C + 1 × 1
    dout : 3 × 1
    seed : κ × 1
    A : m * d × K
    s u : d × K
    e b : m × K
    v : K
    r : m × 1
    mu : 1
    pk : P × 1
    sk : S × 1
    ct : C × 1
  algorithm KeyGen (gin) → (kout)
    seed ← Uniform.tm⟨κ, 1⟩()
    A[0 +: m * d] ← oracle RO(seed[0 +: κ])
    s ← Uniform.tm⟨d, K⟩()
    e ← CBD.tm⟨m, K, eta⟩()
    b ← MatVec.tm⟨m, d, K⟩(A, s, e)
    pk[0 +: κ] ← seed[0 +: κ]
    pk[κ] ← Unpack.tm⟨m, K⟩(b)
    sk ← Unpack.tm⟨d, K⟩(s)
    kout ← Frame.tm⟨P⟩(pk)
    kout[2 * P + 1] ← Frame.tm⟨S⟩(sk)
  algorithm Enc (ein) → (eout)
    parallel i < P
      pk[i] ← ein[2 * κ + 2 + 2 * i]
    mu ← ein[2 * κ + 2 * P + 3]
    b ← Pack.tm⟨m, K⟩(pk[κ])
    A[0 +: m * d] ← oracle RO(pk[0 +: κ])
    r ← Uniform.tm⟨m, 1⟩()
    u ← TMatVec.tm⟨m, d, K⟩(A, r)
    v ← MaskDot.tm⟨m, K⟩(b, r, mu)
    ct ← Unpack.tm⟨d, K⟩(u)
    ct[S] ← Unpack.tm⟨1, K⟩(v)
    eout ← Frame.tm⟨C⟩(ct)
  algorithm Dec (din) → (dout)
    parallel i < S
      sk[i] ← din[2 * κ + 2 + 2 * i]
    parallel i < C
      ct[i] ← din[2 * κ + 2 * S + 3 + 2 * i]
    s ← Pack.tm⟨d, K⟩(sk)
    u ← Pack.tm⟨d, K⟩(ct)
    v ← Pack.tm⟨1, K⟩(ct[S])
    mu ← Decrypt.tm⟨d, K⟩(s, u, v)
    dout ← Frame.tm⟨1⟩(mu)

def regev : Implementation :=
  { regevRaw with
    algorithms := regevRaw.algorithms.map fun a => { a with body := nameOracle "0" a.body } }

theorem regev_valid : regev.Valid := by decide

end SigabaNeo.Lattices.PKE.Regev
