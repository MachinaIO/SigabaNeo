import SigabaNeoStd.Foundations.Game
import SigabaNeoDSL

/-!
# Ciphers: perfect security and semantic security

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Chapter 2: a cipher
`E = (E, D)` defined over `(K, M, C)`, written in the definition language (docs/DSL.md). Two
primitives share its syntax:

* `ShannonCipher p`: correctness and **perfect security** (Definition 2.1, p. 8, in the form of
  a distinguishing game with advantage `0`: for a uniform key, no adversary, at any cost, tells
  `E(k, m₀)` from `E(k, m₁)` for messages of its choice);
* `Cipher p`: correctness and **semantic security** (Attack Game 2.1 and Definition 2.2, p. 16;
  computational ciphers, Definition 2.10, p. 30), with squared advantage measured against
  `2^n` (`Growth.linearExponent`).

**Spaces.** The key space is `K = {0,1}^ℓ` (`keyLen`), and the key is uniform, as in the book
(`k ←R K`). The message space `M` is the set of words whose length lies in `msgLens`. Every
algorithm receives first the parameters `(1^λ, 1^ℓ, msgLens)` (`Cipher.paramsWord`).

**Requirements.** `Correct`: for every key in `K` and message in `M` chosen by the adversary,
`D(k, E(k, m)) = m` with probability `1`. `PerfectlySecure`: the adversary chooses `m₀, m₁ ∈ M`
and gets `E(k, m_b)` for a uniform key; its advantage is `0`. `SemanticallySecure`: the same game
with messages of the same length, at `2^n`.

**Proofs.** `Cipher.Laws p E D` collects what the proofs use about the algorithms at concrete
parameters: `E` has one output, `D` inverts it, and for a uniform key the output law of `E` does
not depend on the message (Theorem 2.1 (iii)). From it, `Cipher.correct_game` proves the
correctness game, and `Cipher.advantage_eq_zero` gives advantage `0` in both distinguishing games
(so perfect security gives semantic security, Example 2.9).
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

/-- The encoded parameters given to every algorithm: `(1^λ, 1^ℓ, msgLens)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, unary p.keyLen, encFinset p.msgLens]

/-- `k` is a key: a word of `ℓ` bits. -/
def IsKey (p : Params) (k : List Bool) : Prop := k.length = p.keyLen

/-- `m` is a message: its length is in `msgLens`. -/
def IsMsg (p : Params) (m : List Bool) : Prop := HasLen p.msgLens m

instance (p : Params) (m : List Bool) : Decidable (IsMsg p m) :=
  inferInstanceAs (Decidable (HasLen p.msgLens m))

end Cipher

open SigabaNeo.DSL in
/-- A Shannon cipher (Boneh–Shoup, Definition 2.1): correct and perfectly secure. -/
sigaba primitive ShannonCipher (p : ℕ → Cipher.Params) where
  given Cipher.paramsWord p

  algorithms
    E (k : Word, m : Word) → (c : Word) random × 1
    D (k : Word, c : Word) → (m : Word)        × 1

  requirement Correct : Pr[wins] ≤ 0 :=
    (k, m) ← receive
    require Cipher.IsKey p k ∧ Cipher.IsMsg p m
    c ← E k m
    m' ← D k c
    wins if m' ≠ m

  requirement PerfectlySecure : Pr[guess] ≤ 0 :=
    (m₀, m₁) ← receive
    require Cipher.IsMsg p m₀ ∧ Cipher.IsMsg p m₁
    k ← uniformWord p.keyLen
    c ← E k (if real then m₁ else m₀)
    send c

open SigabaNeo.DSL in
/-- A semantically secure cipher (Boneh–Shoup, Definitions 2.2 and 2.10): correct, and no
adversary of cost `T` has squared advantage much above `T / 2^n` in Attack Game 2.1. -/
sigaba primitive Cipher (p : ℕ → Cipher.Params) where
  given Cipher.paramsWord p

  algorithms
    E (k : Word, m : Word) → (c : Word) random × 1
    D (k : Word, c : Word) → (m : Word)        × 1

  requirement Correct : Pr[wins] ≤ 0 :=
    (k, m) ← receive
    require Cipher.IsKey p k ∧ Cipher.IsMsg p m
    c ← E k m
    m' ← D k c
    wins if m' ≠ m

  requirement SemanticallySecure : indistinguishable at Growth.linearExponent :=
    (m₀, m₁) ← receive
    require Cipher.IsMsg p m₀ ∧ Cipher.IsMsg p m₁ ∧ m₀.length = m₁.length
    k ← uniformWord p.keyLen
    c ← E k (if real then m₁ else m₀)
    send c

/-! ## Proofs from the laws of the algorithms -/

namespace Cipher

open SigabaNeo.DSL

/-- What the proofs use about the calls `E` and `D` of a cipher at concrete parameters `p`. -/
structure Laws (p : Params) (E D : Word → Word → AlgCall Word) : Prop where
  /-- On a key and a message, `E` outputs one word. -/
  single : ∀ k m, IsKey p k → IsMsg p m → ∀ o ∈ (E k m).law.support, ∃ c, o = [c]
  /-- `D(k, E(k, m)) = m`. -/
  correct : ∀ k m, IsKey p k → IsMsg p m → ∀ c, [c] ∈ (E k m).law.support →
    ∀ o ∈ (D k c).law.support, o = [m]
  /-- For a uniform key, the outputs of `E` have the same law for every message (Theorem 2.1
  (iii)). -/
  perfect : ∀ m₀ m₁, IsMsg p m₀ → IsMsg p m₁ →
    (uniformWord p.keyLen).bind (fun k => (E k m₀).law) =
      (uniformWord p.keyLen).bind (fun k => (E k m₁).law)

/-- **Correctness** from the laws. -/
theorem correct_game {ops : ℕ} (p : Params) {E D : Word → Word → AlgCall Word}
    (h : Laws p E D) (pw : Word) :
    PrWinsLe ops (Prog.recv fun x : Word × Word => match x with
      | (k, m) => Prog.require (IsKey p k ∧ IsMsg p m)
          (Drawable.prog (E k m) fun c => Drawable.prog (D k c) fun m' =>
            Prog.winsIf (m' ≠ m))) pw 0 := by
  refine PrWinsLe.of_forall_inputs (fun ⟨k, m⟩ => Prog.closed_require _ (Prog.closed_drawable_call _
    fun _ => Prog.closed_drawable_call _ fun _ => Prog.closed_winsIf _)) le_rfl fun ⟨k, m⟩ hadm => ?_
  simp only
  by_cases hP : IsKey p k ∧ IsMsg p m
  · unfold DSL.prob
    rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr, ENNReal.toReal_zero]
    rw [Set.disjoint_left]
    intro e he hwin
    simp only [Prog.drain_require, hP, and_self, ite_true, Prog.drain_drawable_call,
      PMF.mem_support_bind_iff] at he
    obtain ⟨o, ho, he⟩ := he
    obtain ⟨c, rfl⟩ := h.single k m hP.1 hP.2 o ho
    simp only [Prog.decodeOuts_single, Prog.decode_word, Prog.drain_drawable_call,
      PMF.mem_support_bind_iff] at he
    obtain ⟨o', ho', he⟩ := he
    rw [h.correct k m hP.1 hP.2 c ho o' ho'] at he
    simp only [Prog.decodeOuts_single, Prog.decode_word, Prog.drain_winsIf,
      PMF.support_pure, Set.mem_singleton_iff] at he
    subst he
    simp [Result.wins] at hwin
  · exfalso
    have := hadm (Prog.lose, Ctx.violate {}) (by simp [hP])
    simp [Ctx.violate] at this

/-- The distinguishing game of a cipher after the adversary's messages `(m₀, m₁)`, with the
admissibility condition `Q` on them. -/
noncomputable def gameBody (p : Params) (Q : Word → Word → Prop) (E : Word → Word → AlgCall Word)
    (real : Bool) : Word × Word → Prog Unit := fun x => match x with
  | (m₀, m₁) => Prog.require (Q m₀ m₁)
      (Drawable.prog (uniformWord p.keyLen) fun k =>
        Drawable.prog (E k (if real then m₁ else m₀)) fun c => Prog.give c (Prog.done ()))

/-- The distinguishing game of a cipher. -/
noncomputable def game (p : Params) (Q : Word → Word → Prop) (E : Word → Word → AlgCall Word)
    (real : Bool) : Prog Unit :=
  Prog.recv (gameBody p Q E real)

/-- **Advantage `0`.** With messages in `M`, the two worlds of the game run alike, and no
algorithm faults: no adversary, at any cost, has an advantage. -/
theorem advantage_eq_zero {ops : ℕ} (p : Params) {E D : Word → Word → AlgCall Word}
    (h : Laws p E D) (Q : Word → Word → Prop) (hQ : ∀ m₀ m₁, Q m₀ m₁ → IsMsg p m₀ ∧ IsMsg p m₁)
    (pw : Word) (A : Machine ops) : advantage (game p Q E) pw A = 0 := by
  have hkey : ∀ k ∈ (uniformWord p.keyLen).support, IsKey p k :=
    fun k hk => Cslib.BitString.length_of_mem_support_uniformList hk
  apply SigabaNeo.DSL.advantage_eq_zero
  · refine run_recv_congr (fun ⟨_, _⟩ => by simp [gameBody]) (fun ⟨m₀, m₁⟩ c => ?_)
      (fun ⟨m₀, m₁⟩ c => ?_) pw A
    · simp only [gameBody]
      by_cases hq : Q m₀ m₁
      · simp only [Prog.advance_require, hq, ite_true, Prog.advance_drawable,
          Prog.advance_drawable_call]
        rw [← PMF.bind_bind, ← PMF.bind_bind]
        simp only [ite_true, Bool.false_eq_true, ite_false]
        rw [h.perfect m₁ m₀ (hQ _ _ hq).2 (hQ _ _ hq).1]
      · simp [hq]
    · simp only [gameBody]
      by_cases hq : Q m₀ m₁
      · simp only [Prog.drain_require, hq, ite_true, Prog.drain_drawable,
          Prog.drain_drawable_call]
        rw [← PMF.bind_bind, ← PMF.bind_bind]
        simp only [ite_true, Bool.false_eq_true, ite_false]
        rw [h.perfect m₁ m₀ (hQ _ _ hq).2 (hQ _ _ hq).1]
      · simp [hq]
  · intro r hr
    have hclosed : ∀ x, (gameBody p Q E true x).Closed := fun ⟨_, _⟩ =>
      Prog.closed_require _ (Prog.closed_drawable _ fun _ => Prog.closed_drawable_call _ fun _ =>
        Prog.closed_give _ (Prog.closed_done _))
    rcases run_recv_final hclosed pw A r hr with hw | ⟨⟨m₀, m₁⟩, hw⟩
    · simp only [Prod.mk.injEq] at hw
      rw [hw.1, hw.2]
      exact ⟨rfl, nofun⟩
    · simp only [gameBody] at hw
      by_cases hq : Q m₀ m₁
      · simp only [Prog.drain_require, hq, ite_true, Prog.drain_drawable,
          Prog.drain_drawable_call, PMF.mem_support_bind_iff] at hw
        obtain ⟨k, hk, o, ho, hw⟩ := hw
        obtain ⟨c, rfl⟩ := h.single k _ (hkey k hk) (hQ _ _ hq).2 o ho
        simp only [Prog.decodeOuts_single, Prog.decode_word, Prog.drain_give, Prog.drain_done,
          PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hw
        rw [hw.1, hw.2]
        exact ⟨rfl, nofun⟩
      · simp only [Prog.drain_require, hq, ite_false, PMF.support_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at hw
        rw [hw.1, hw.2]
        exact ⟨rfl, nofun⟩

end Cipher

/-- **Correctness and perfect security** of a Shannon cipher from the laws of its algorithms. -/
theorem ShannonCipher.props_of_laws (p : ℕ → Cipher.Params) (impl : ℕ → Impl ShannonCipher.sig)
    (h : ∀ n, Cipher.Laws (p n)
      (fun k m => DSL.AlgCall.ofImpl (impl n) .E (Cipher.paramsWord (p n)) [k, m])
      (fun k c => DSL.AlgCall.ofImpl (impl n) .D (Cipher.paramsWord (p n)) [k, c])) :
    (ShannonCipher p).prop .Correct impl ∧ (ShannonCipher p).prop .PerfectlySecure impl := by
  refine ⟨fun n => Cipher.correct_game _ (h n) _, fun n A _ => ?_⟩
  have := Cipher.advantage_eq_zero (p n) (h n) (fun m₀ m₁ => Cipher.IsMsg (p n) m₀ ∧
    Cipher.IsMsg (p n) m₁) (fun _ _ hq => hq) (DSL.encode (Cipher.paramsWord (p n))) A
  exact abs_nonpos_iff.mpr this

/-- **Correctness and semantic security** of a cipher from the laws of its algorithms
(Example 2.9: perfect security gives advantage `0`). -/
theorem Cipher.props_of_laws (p : ℕ → Cipher.Params) (impl : ℕ → Impl Cipher.sig)
    (h : ∀ n, Cipher.Laws (p n)
      (fun k m => DSL.AlgCall.ofImpl (impl n) .E (Cipher.paramsWord (p n)) [k, m])
      (fun k c => DSL.AlgCall.ofImpl (impl n) .D (Cipher.paramsWord (p n)) [k, c])) :
    (Cipher p).prop .Correct impl ∧ (Cipher p).prop .SemanticallySecure impl := by
  refine ⟨fun n => Cipher.correct_game _ (h n) _, ?_⟩
  refine DSL.IndistAt.of_advantage_eq_zero _ fun n A _ => ?_
  exact Cipher.advantage_eq_zero (p n) (h n) (fun m₀ m₁ => Cipher.IsMsg (p n) m₀ ∧
    Cipher.IsMsg (p n) m₁ ∧ m₀.length = m₁.length) (fun _ _ hq => ⟨hq.1, hq.2.1⟩)
    (DSL.encode (Cipher.paramsWord (p n))) A

end SigabaNeo.Foundations
