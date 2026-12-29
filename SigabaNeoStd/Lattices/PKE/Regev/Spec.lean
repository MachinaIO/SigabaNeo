import SigabaNeoStd.Lattices.PKE.Regev.Circuit
import SigabaNeoStd.Lattices.PKE.BitPKE
import SigabaNeoStd.Lattices.PKE.Regev.Registry
import SigabaNeoStd.Lattices.PKE.Regev.Leftover

/-!
# The statements that connect the Regev circuit to the scheme

Definitions shared by the proofs of the Regev submission:

* the words of keys and ciphertexts (`pkWord`, `skWord`, `ctWord`) and the matrix read from an
  answer of the random oracle (`matOf`);
* `KeyGenSpec`, `EncSpec`, `DecSpec`: the law of each algorithm of the circuit, run as a program
  against any stateful oracle (`SigabaNeoStd.Lattices.PKE.Regev.Run` proves them);
* the IND-CPA reduction: `simHandler` and `simulate`, the adversary run against a simulated
  challenger and random oracle on an LWE pair; `Realizes κ A b B`, a circuit program `B` whose run on
  the encoded pair is that simulation; and `Efficient`, such programs exist with a cost at most a
  fixed factor of the adversary's (`SigabaNeoStd.Lattices.PKE.Regev.Reduction`).
-/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.Ops

open SigabaNeo.DSL SigabaNeo.Circuit Cslib Filter Matrix
open Regev.Math (Zq Vec Mat Public Cipher Coins unif errors samples encrypt decrypt dim width rows
  noise matrixBits)

/-! ### The wire types chosen by this submission -/

namespace Math

noncomputable abbrev problem : Primitive :=
  BitPKE (fun _ ↦ Bits) (fun _ ↦ Bits) (fun _ ↦ Bits)
noncomputable abbrev oracle : Oracle := Oracle.join problem.oracles

end Math

/-! ### Words -/

/-- An element of `Z_{2^K}` as `K` bits, most significant first. -/
def zword (K : ℕ) (x : Zq K) : Bits := Component.bitsBE K x.val

/-- A vector, entry after entry. -/
def vecWord {n K : ℕ} (v : Vec n K) : Bits := (List.ofFn v).flatMap (zword K)

/-- A matrix, row-major. -/
def matWord {m n K : ℕ} (A : Mat m n K) : Bits := (List.ofFn fun i => vecWord (A i)).flatten

/-- The `m × n` matrix read from a word: entry `(i, j)` is the `K`-bit chunk `i n + j`, as
`Program.wordIn` reads the answer of the random oracle into the circuit's buffer `A`. -/
def matOf (m n K : ℕ) (a : Bits) : Mat m n K :=
  Matrix.of fun i j => (((chunks (m * n) K a).getD (i.val * n + j.val) 0 : ℕ) : Zq K)

/-- The public key: the seed, then `b`. -/
def pkWord {m K : ℕ} (ρ : Bits) (b : Vec m K) : Bits := ρ ++ vecWord b

/-- The secret key. -/
def skWord {n K : ℕ} (s : Vec n K) : Bits := vecWord s

/-- The ciphertext: `u`, then `v`. -/
def ctWord {n K : ℕ} (c : Cipher n K) : Bits := vecWord c.1 ++ zword K c.2

/-- The tuple every algorithm receives first. -/
def input (κ : ℕ) : Bits := bits (unary κ)

/-- The law of a seed: `κ` uniform bits. -/
noncomputable def seedLaw (κ : ℕ) : PMF Bits := (unif (Fin κ → Bool)).map List.ofFn

/-- Algorithm `alg` of the circuit at `κ`, with the random oracle's two algorithms as channels. -/
def prog (κ : ℕ) (alg : String) : Program 2 := ⟨regev, alg, κ⟩

/-! ### The laws of the algorithms -/

/-- Key generation: a seed, one query of the random oracle (`Hash`, channel `0`) on it, a uniform
secret and centered binomial errors. -/
def KeyGenSpec : Prop :=
  ∀ (κ : ℕ) {σ : Type} (O : Fin 2 × Bits → StateT σ PMF Bits) (s₀ : σ),
    (prog κ "KeyGen").runWith O (encodeTuple [input κ]) s₀ =
      (seedLaw κ).bind fun ρ => (O (0, ρ) s₀).bind fun r =>
        (unif (Vec (dim κ) (width κ))).bind fun s =>
          (errors (rows κ) (width κ) (noise κ)).map fun e =>
            (encodeTuple [pkWord ρ (matOf (rows κ) (dim κ) (width κ) r.1 *ᵥ s + e), skWord s],
              r.2)

/-- Encryption of `μ` under a well-formed public key: one query of the random oracle on the seed,
then uniform coins. -/
def EncSpec : Prop :=
  ∀ (κ : ℕ) {σ : Type} (O : Fin 2 × Bits → StateT σ PMF Bits) (s₀ : σ) (ρ : Bits)
    (b : Vec (rows κ) (width κ)) (μ : Bool), ρ.length = κ →
    (prog κ "Enc").runWith O (encodeTuple [input κ, pkWord ρ b, [μ]]) s₀ =
      (O (0, ρ) s₀).bind fun r =>
        (unif (Coins (rows κ))).map fun c =>
          (encodeTuple [ctWord (encrypt (matOf (rows κ) (dim κ) (width κ) r.1, b) μ c)], r.2)

/-- Decryption of a well-formed ciphertext with a well-formed secret key: no query. -/
def DecSpec : Prop :=
  ∀ (κ : ℕ) {σ : Type} (O : Fin 2 × Bits → StateT σ PMF Bits) (s₀ : σ)
    (s : Vec (dim κ) (width κ)) (c : Cipher (dim κ) (width κ)),
    (prog κ "Dec").runWith O (encodeTuple [input κ, skWord s, ctWord c]) s₀ =
      PMF.pure (encodeTuple [[decrypt s c]], s₀)

/-! ### The simulated game of the reduction -/

/-- The state of the simulation: the table of the random oracle (oldest first) and whether the
challenge was answered. -/
structure SimState where
  table : List (Bits × Bits) := []
  used : Bool := false

/-- The law of a fresh answer of the random oracle. -/
noncomputable def roAnswer (κ : ℕ) : PMF Bits := (unif (BitVec (matrixBits κ))).map bits

/-- The challenger of the left-or-right game and the random oracle, simulated with the public key
`p` (expanded) and the seed `ρ`, on the adversary's channels: `0` messages (the game sends
none), `1` the random oracle's `Hash`, `2` its private `Program` (closed to the adversary), `3`
the public key, `4` the one challenge. -/
noncomputable def simHandler (κ : ℕ) (b : Bool) (p : Public (rows κ) (dim κ) (width κ))
    (ρ : Bits) : Fin 5 × Bits → StateT SimState PMF Bits := fun q st =>
  match q.1.val with
  | 1 => match st.table.lookup q.2 with
    | some y => PMF.pure (y, st)
    | none => (roAnswer κ).map fun y => (y, { st with table := st.table ++ [(q.2, y)] })
  | 3 => PMF.pure (pkWord ρ p.2, st)
  | 4 => match decodeLR q.2, st.used with
    | some (x, y), false => (unif (Coins (rows κ))).map fun c =>
        (ctWord (encrypt p (if b then y else x) c), { st with used := true })
    | _, _ => PMF.pure ([], st)
  | _ => PMF.pure ([], st)

/-- The adversary's output against the simulated game on the expanded public key `p`: a fresh seed
whose answer is the matrix of `p`. -/
noncomputable def simulate (κ : ℕ) (A : Program 5) (b : Bool)
    (p : Public (rows κ) (dim κ) (width κ)) : PMF Bits :=
  (seedLaw κ).bind fun ρ =>
    (A.runWith (simHandler κ b p ρ) (input κ) { table := [(ρ, matWord p.1)] }).map Prod.fst

/-- The adversary guesses `true`. -/
def accepts (w : Bits) : Bool := w == [true]

/-- `B` runs the simulation on the encoded LWE pair. -/
def Realizes (κ : ℕ) (A : Program 5) (b : Bool) (B : Program) : Prop :=
  ∀ p : Public (rows κ) (dim κ) (width κ), B.run (Regev.Math.instanceWord p) = simulate κ A b p

/-- Adversaries costing more than this win nothing worth reducing. -/
def budget (κ : ℕ) : ℕ := 2 ^ κ

/-- The cost of an adversary of the left-or-right game, its queries to the random oracle charged. -/
noncomputable def advCost (κ : ℕ) (A : Program 5) : ℕ := A.costWith (Ext.advCost Regev.Math.oracle κ)

/-- For every adversary within the budget, both simulations are circuit programs costing at most a
factor `F κ ≤ 2^{28 κ}` more. -/
def Efficient : Prop :=
  ∃ F : ℕ → ℕ, (∀ᶠ κ in atTop, F κ ≤ 2 ^ (28 * κ)) ∧
    ∀ᶠ κ in atTop, ∀ A : Program 5, advCost κ A ≤ budget κ → ∀ b : Bool,
      ∃ B : Program, Realizes κ A b B ∧ B.cost ≤ F κ * advCost κ A

end SigabaNeo.Lattices.PKE.Regev
