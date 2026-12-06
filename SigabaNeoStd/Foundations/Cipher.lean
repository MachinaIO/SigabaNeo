import SigabaNeoStd.Foundations.Game

/-!
# Ciphers: perfect security and semantic security

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Chapter 2: a cipher
`E = (E, D)` defined over `(K, M, C)`. Two primitives share its syntax:

* `ShannonCipher p`: correctness and **perfect security** (Definition 2.1, p. 8;
  formulation (iii) of Theorem 2.1);
* `Cipher p`: correctness and **semantic security** (Attack Game 2.1 and Definition 2.2,
  p. 16; computational ciphers, Definition 2.10, p. 30).

**Spaces.** The key space is `K = {0,1}^ℓ` (`keyLen`), and the key is uniform, as in the book
(`k ←R K`). The message space `M` is the set of words whose length lies in `msgLens` (a single
length for fixed-length ciphers such as the one-time pad of Example 2.1, a range for the
variable-length one-time pad of Example 2.3). The ciphertext space is the implementation's.

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `E` | `k`, `m` | `c` | yes |
| `D` | `k`, `c` | `m` | no |

Each receives first the parameters `(1^λ, 1^ℓ, msgLens)`. `E` may be probabilistic (Definition
2.10, item 4; a Shannon cipher is the special case of a deterministic `E`). `D` outputs a word;
an output that is not the message is a failure of correctness (the book's `reject` is any such
word).

**Propositions.**

1. `Correct`: for every key `k ∈ {0,1}^ℓ`, every `m ∈ M` and every `c` that `E(k, m)` may
   output, `D(k, c) = m` (Definition 2.10, item 6; the correctness property of Section 2.1.1),
   that is `Pr[D(k, E(k, m)) = m] = 1`.
2. `PerfectlySecure` (Shannon cipher): for `k ←R K`, the random variables `E(k, m)` have the
   same law for all `m ∈ M` (Theorem 2.1 (iii), equivalent to Definition 2.1; for a probabilistic
   `E` this is the statement of Definition 2.1 with its coins included).
3. `SemanticallySecure` with `λ` bits (Attack Game 2.1): the adversary `A : Machine 1` sends
   `(m₀, m₁)` (a word `encodeTuple [m₀, m₁]`, both in `M` and of the same length) on its only
   channel; the challenger draws `k ←R K` and answers `c ← E(k, m_b)`; later queries are answered
   with the empty word, and so are malformed ones. For every adversary,
   `2^λ · SSadv[A, E]² ≤ cost A`, where `SSadv[A, E] = |Pr[W₀] − Pr[W₁]|` and `W_b` is the
   event that `A` outputs `1` in Experiment `b`.

**Perfect security implies semantic security** (Example 2.9):
`Cipher.semanticallySecure_of_perfectlySecure`, at the end of this file.

**Cost.** The steps of one run each of `E` and `D` at their worst case (the machine's clock), plus
the description length of each machine.
-/

namespace SigabaNeo.Foundations

namespace Cipher

/-- The parameters of a cipher. -/
structure Params where
  /-- `λ`: the bits of security of semantic security. -/
  secBits : ℕ
  /-- `ℓ`: keys are uniform in `{0,1}^ℓ`. -/
  keyLen : ℕ
  /-- The message space: the words whose length is in `msgLens`. -/
  msgLens : Finset ℕ

/-- The algorithms: `E` (`0`) and `D` (`1`). -/
abbrev Alg := Fin 2

/-- `E`, the algorithm `0`. -/
def Alg.enc : Alg := 0

/-- `D`, the algorithm `1`. -/
def Alg.dec : Alg := 1

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.enc then
    { name := "E", inputs := ["k", "m"], outputs := ["c"], randomized := true }
  else
    { name := "D", inputs := ["k", "c"], outputs := ["m"], randomized := false }

/-- The encoded parameters given to every algorithm: `(1^λ, 1^ℓ, msgLens)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, unary p.keyLen, encFinset p.msgLens]

/-- `m` is a message: its length is in `msgLens`. -/
def IsMsg (p : Params) (m : List Bool) : Prop := HasLen p.msgLens m

instance (p : Params) (m : List Bool) : Decidable (IsMsg p m) :=
  inferInstanceAs (Decidable (HasLen p.msgLens m))

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- `E(k, m)`: the law of the ciphertext. -/
noncomputable def enc (k m : List Bool) : PMF (List Bool) :=
  out1 impl Alg.enc (paramsWord p) [k, m]

/-- `D(k, c)`: the law of its output (a point mass: `D` is deterministic). -/
noncomputable def dec (k c : List Bool) : PMF (List Bool) :=
  out1 impl Alg.dec (paramsWord p) [k, c]

/-- The law of `D(k, E(k, m))`. -/
noncomputable def decryptLaw (k m : List Bool) : PMF (List Bool) :=
  (enc p impl k m).bind (dec p impl k)

/-- The law of `E(k, m)` for `k ←R K`. -/
noncomputable def cipherLaw (m : List Bool) : PMF (List Bool) :=
  (uniformWord p.keyLen).bind fun k => enc p impl k m

end Algorithms

/-- Correctness: `D(k, E(k, m)) = m` with probability `1` for every key and every message. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ k m : List Bool, k.length = p.keyLen → IsMsg p m → decryptLaw p impl k m m = 1

/-- Perfect security (Definition 2.1, in the form (iii) of Theorem 2.1): for a uniform key, the
ciphertext has the same law for every message. -/
def PerfectlySecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ m₀ m₁ : List Bool, IsMsg p m₀ → IsMsg p m₁ → cipherLaw p impl m₀ = cipherLaw p impl m₁

/-! ### Semantic security (Attack Game 2.1) -/

/-- The challenger of Experiment `b`, with the key `k`: the first well-formed query
`(m₀, m₁)` is answered with `E(k, m_b)`; the state records whether it was answered. -/
noncomputable def ssOracle (p : Params) (impl : Impl sig) (b : Bool) (k : List Bool) :
    Fin 1 × List Bool → StateT Bool PMF (List Bool) := fun q done =>
  if done then PMF.pure ([], done) else
    match decodeArgs 2 q.2 with
    | some [m₀, m₁] =>
      if IsMsg p m₀ ∧ IsMsg p m₁ ∧ m₀.length = m₁.length then
        (enc p impl k (if b then m₁ else m₀)).map fun c => (c, true)
      else PMF.pure ([], done)
    | _ => PMF.pure ([], done)

/-- Experiment `b` of Attack Game 2.1: `k ←R K`, then the adversary runs on `(1^λ, 1^ℓ, msgLens)`
against the challenger. -/
noncomputable def ssExp (p : Params) (impl : Impl sig) (b : Bool) (A : Machine 1) :
    PMF (List Bool × Bool) :=
  (uniformWord p.keyLen).bind fun k => A.runWith (ssOracle p impl b k) (paramsWord p) false

/-- Squared distinguishing advantage measured against the family's target growth. -/
def SemanticallySecure (p : ℕ → Params) (impl : ℕ → Impl sig) (target : Growth) : Prop :=
  HardGame (fun n A => (outputsOne (ssExp (p n) (impl n) false A) -
    outputsOne (ssExp (p n) (impl n) true A)) ^ 2) target

/-- The cost: one run each of `E` and `D` at their worst-case steps, plus the description length
of each machine. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.enc).time + (impl.machine Alg.dec).time +
    ((impl.machine Alg.enc).descLen + (impl.machine Alg.dec).descLen)

end Cipher

/-- A Shannon cipher at the parameters `p`: correctness (`0`) and perfect security (`1`). -/
def ShannonCipher (p : ℕ → Cipher.Params) : Primitive where
  encodeParams n := Cipher.paramsWord (p n)
  Alg := Cipher.Alg
  sig := Cipher.sig
  PropIndex := Fin 2
  target := Growth.linearExponent
  prop i _ impl := ∀ n, if i = 0 then Cipher.Correct (p n) (impl n) else Cipher.PerfectlySecure (p n) (impl n)
  cost _ impl := Cipher.cost impl

/-- A semantically secure cipher at the parameters `p`: correctness (`0`) and semantic security
(`1`). -/
def Cipher (p : ℕ → Cipher.Params) : Primitive where
  encodeParams n := Cipher.paramsWord (p n)
  Alg := Cipher.Alg
  sig := Cipher.sig
  PropIndex := Fin 2
  target := Growth.linearExponent
  prop i t impl := if i = 0 then ∀ n, Cipher.Correct (p n) (impl n)
    else Cipher.SemanticallySecure p impl t
  cost _ impl := Cipher.cost impl


/-! ## Perfect security implies semantic security

Boneh–Shoup (v0.6), Example 2.9 (p. 17): a perfectly secure cipher has `SSadv[A, E] = 0` for
every adversary, so it is semantically secure (the book states it for deterministic ciphers; the
proof here covers a probabilistic `E` as well, with perfect security in the form of
`Cipher.PerfectlySecure`). Here, for the primitives `ShannonCipher` and `Cipher` above:

* `Cipher.ssExp_eq_of_perfectlySecure`: for a perfectly secure implementation, the two
  experiments of Attack Game 2.1 have the **same law** (output and final challenger state), for
  every adversary.
* `Cipher.semanticallySecure_of_perfectlySecure`: hence `SemanticallySecure` at every `λ`.

The argument is the book's: the challenger uses its key only to answer the first well-formed
query, and the law of that answer, `E(k, m_b)` for a uniform `k`, does not depend on `b`. It rests
on a generic lemma about stateful oracles that use a secret once (`bind_runWith_oneShot`): if the
oracles `O b k` answer `[]` after their first answer (state `true`), and at state `false` either
answer `[]` without changing state or answer from a law `g b k` with `μ.bind (g false) =
μ.bind (g true)`, then averaging the run of any oracle program over `k ← μ` gives the same law for
`b = false` and `b = true`.
-/

open Cslib

namespace OneShot

variable {Q α : Type}

/-- Two oracles that answer `[]` from the state `true`, and stay there, run every program alike
from that state. -/
theorem runWith_done_congr (O O' : Q → StateT Bool PMF (List Bool))
    (hO : ∀ q, O q true = PMF.pure ([], true)) (hO' : ∀ q, O' q true = PMF.pure ([], true))
    (P : ProbOracleComp (fun _ : Q => List Bool) α) :
    ProbOracleComp.runWith O P true = ProbOracleComp.runWith O' P true := by
  induction P using ProbOracleComp.induction with
  | pure a => simp
  | sample_bind n cont ih =>
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind]
    exact congrArg _ (funext ih)
  | query_bind q cont ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_query]
    erw [hO q, hO' q]
    rw [PMF.pure_bind, PMF.pure_bind]
    exact ih []

/-- **One-shot secrets.** Oracles `O b k` that answer `[]` once they have answered (state `true`),
and at state `false` either answer `[]` without changing state, or answer from a law `g b k` and
move to `true`, where `μ.bind (g false) = μ.bind (g true)`: averaged over `k ← μ`, every oracle
program has the same joint law of output and final state against `O false k` and `O true k`. -/
theorem bind_runWith_oneShot {K : Type} (μ : PMF K) (O : Bool → K → Q → StateT Bool PMF (List Bool))
    (hdone : ∀ b k q, O b k q true = PMF.pure ([], true))
    (hfresh : ∀ q, (∀ b k, O b k q false = PMF.pure ([], false)) ∨
      ∃ g : Bool → K → PMF (List Bool),
        (∀ b k, O b k q false = (g b k).map (fun c => (c, true))) ∧
          μ.bind (g false) = μ.bind (g true))
    (P : ProbOracleComp (fun _ : Q => List Bool) α) :
    μ.bind (fun k => ProbOracleComp.runWith (O false k) P false) =
      μ.bind (fun k => ProbOracleComp.runWith (O true k) P false) := by
  induction P using ProbOracleComp.induction with
  | pure a => simp
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind]
    rw [PMF.bind_comm, PMF.bind_comm μ]
    exact congrArg _ (funext ih)
  | query_bind q cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    rcases hfresh q with h | ⟨g, hg, hμ⟩
    · have e : ∀ b k, (O b k q false).bind
          (fun x => ProbOracleComp.runWith (O b k) (cont x.1) x.2) =
          ProbOracleComp.runWith (O b k) (cont []) false := by
        intro b k
        erw [h b k]
        rw [PMF.pure_bind]
      simp only [e]
      exact ih []
    · let G : List Bool → PMF (α × Bool) := fun c =>
        ProbOracleComp.runWith (fun _ _ => PMF.pure ([], true)) (cont c) true
      have e : ∀ b k, (O b k q false).bind
          (fun x => ProbOracleComp.runWith (O b k) (cont x.1) x.2) = (g b k).bind G := by
        intro b k
        erw [hg b k]
        rw [PMF.bind_map]
        congr 1
        funext c
        exact runWith_done_congr _ _ (hdone b k) (fun _ => rfl) (cont c)
      simp only [e]
      rw [← PMF.bind_bind, ← PMF.bind_bind, hμ]

end OneShot

namespace Cipher

/-- **For a perfectly secure cipher, the two experiments of Attack Game 2.1 have the same law.** -/
theorem ssExp_eq_of_perfectlySecure (p : Params) (impl : Impl sig) (h : PerfectlySecure p impl)
    (A : Machine 1) : ssExp p impl false A = ssExp p impl true A := by
  unfold ssExp Machine.runWith
  refine OneShot.bind_runWith_oneShot (uniformWord p.keyLen) (fun b k => ssOracle p impl b k)
    (fun b k q => by simp [ssOracle]) (fun q => ?_) _
  rcases hq : decodeArgs 2 q.2 with _ | ⟨_ | ⟨m₀, _ | ⟨m₁, _ | ⟨m₂, rest⟩⟩⟩⟩
  · exact Or.inl fun b k => by simp [ssOracle, hq]
  · exact Or.inl fun b k => by simp [ssOracle, hq]
  · exact Or.inl fun b k => by simp [ssOracle, hq]
  · by_cases hv : IsMsg p m₀ ∧ IsMsg p m₁ ∧ m₀.length = m₁.length
    · refine Or.inr ⟨fun b k => enc p impl k (if b then m₁ else m₀), fun b k => ?_, ?_⟩
      · simp [ssOracle, hq, hv]
      · exact h m₀ m₁ hv.1 hv.2.1
    · exact Or.inl fun b k => by simp [ssOracle, hq, hv]
  · exact Or.inl fun b k => by simp [ssOracle, hq]

/-- **Perfect security implies semantic security** (at every `λ`): the advantage is `0`. -/
theorem semanticallySecure_of_perfectlySecure (p : ℕ → Params) (impl : ℕ → Impl sig)
    (h : ∀ n, PerfectlySecure (p n) (impl n)) (target : Growth) :
    SemanticallySecure p impl target := by
  intro ε hε
  apply Filter.Eventually.of_forall
  intro n A
  change _ * (outputsOne (ssExp (p n) (impl n) false A) - outputsOne (ssExp (p n) (impl n) true A)) ^ 2 ≤ _
  rw [ssExp_eq_of_perfectlySecure _ _ (h n) A, sub_self]
  simp

end Cipher

end SigabaNeo.Foundations
