import SigabaNeoDSL

/-! Examples of the DSL (docs/DSL.md). -/

namespace SigabaNeo.DSL.Tests

open SigabaNeo SigabaNeo.DSL

/-- A universe of attributes and messages. -/
structure Universe where
  Attr : Type
  Msg : Type
  [encAttr : Encoding Attr]
  [encMsg : Encoding Msg]
  Req : Type
  req : Req → Attr → Prop
  desc : Word

attribute [instance] Universe.encAttr Universe.encMsg

/-- `1^k`. -/
def unary (k : ℕ) : Word := List.replicate k true

/-- Predicate encryption (BTVW17, Section 3.2). -/
sigaba primitive PE (U : ℕ → Universe) (κ q qk : ℕ → ℕ) (target : Growth) where
  given (unary n, unary κ, U.desc)

  algorithms
    Setup  ()                                  → (mpk, msk : Word)  random  × 1
    KeyGen (msk : Word, C : Word)              → (sk : Word)        random  × qk
    Enc    (mpk : Word, x : U.Attr, μ : U.Msg) → (ct : Word)        random  × q
    Dec    (sk : Word, C : Word, ct : Word)    → (μ : U.Msg)                × q
    Eval   (C : Word, x : U.Attr)              → (b : Bool)                 × 0

  def Authorized (C : Word) (x : U.Attr) := Eval C x returns true

  requirement Correct : Pr[wins] ≤ 2 ^ (-(κ : ℤ)) :=
    (x, C, μ) ← receive
    require Authorized C x
    (mpk, msk) ← Setup
    sk ← KeyGen msk C
    ct ← Enc mpk x μ
    μ' ← Dec sk C ct
    wins if μ' ≠ μ

  requirement AttributeHiding : indistinguishable at target :=
    simulator Sim (mpk : Word) → (ct : Word)
    x ← receive
    (mpk, msk) ← Setup
    send mpk
    oracle KeyGen (C : Word) := require ¬ Authorized C x; KeyGen msk C
    μ ← receive
    ct ← if real then Enc mpk x μ else Sim mpk
    send ct

  requirement Expressive := ∀ r, ∃ C, ∀ x, Authorized C x ↔ U.req r x

#check @PE
#check PE.Alg.Setup
#check PE.Req.AttributeHiding
#sigaba_show PE

/-- Signatures: EUF-CMA with the signing log. -/
sigaba primitive Sig (target : Growth) where
  given (unary n)
  algorithms
    KeyGen ()                        → (vk, sk : Word)  random × 1
    Sign   (sk : Word, m : Word)     → (σ : Word)       random × 1
    Verify (vk : Word, m : Word, σ : Word) → (ok : Bool)        × 1

  requirement Unforgeable : wins at target :=
    (vk, sk) ← KeyGen
    send vk
    oracle Sign (m : Word) := Sign sk m
    (m, σ) ← receive
    ok ← Verify vk m σ
    wins if ok = true ∧ m ∉ Sign.queries

/-- A random-oracle game with a lazily sampled oracle and a query limit. -/
sigaba primitive ROHash (ℓ : ℕ → ℕ) (target : Growth) where
  given (unary n)
  algorithms
    Hash (x : Word) → (h : Word) × 1
  requirement Collision : wins at target :=
    oracle H (s : Word) memo limit (2 ^ n) := h ← $ Fin (2 ^ ℓ); h
    (a, b) ← receive
    wins if a ≠ b ∧ ∃ h, (a, h) ∈ H.log ∧ (b, h) ∈ H.log

/-- Decision Module-LWE (illustration). -/
sigaba assumption ToyLWE (m k q : ℕ) [NeZero q] : indistinguishable :=
  A ← $ Matrix (Fin m) (Fin k) (ZMod q)
  s ← $ (Fin k → ZMod q)
  e ← $ (Fin m → Fin 2)
  u ← $ (Fin m → ZMod q)
  send (A, if real then (fun i => (∑ j, A i j * s j) + (e i : ZMod q)) else u)

sigaba assumption ToySearch (m k q : ℕ) [NeZero q] : wins :=
  A ← $ Matrix (Fin m) (Fin k) (ZMod q)
  s ← $ (Fin k → ZMod q)
  send (A, fun i => ∑ j, A i j * s j)
  s' ← receive
  wins if s' = s

sigaba assumption ToyLWE.Square (k q : ℕ) [NeZero q] := ToyLWE k k q

sigaba register ToyLWE.registered (κ : ℕ)
  strength growth(2 ^ (0.292 * n))
  at size n := ToyLWE (2 * n) n (n ^ κ + 2)

#check (ToyLWE.registered : Assumption)


/-! ### Semantics checks -/

-- The cost is fixed by the algorithm table: each algorithm counted `k` times costs `k · time`,
-- plus its description once if `k > 0`.
example (t : Growth) (n : ℕ) (impl : Impl Sig.sig) :
    (Sig t).cost n impl = ∑ a : Sig.Alg, ((1 : ℕ) * (impl.machine a).time +
      if (1 : ℕ) = 0 then 0 else (impl.machine a).descLen) := by
  simp only [Sig, PrimitiveSpec.toPrimitive, PrimitiveSpec.cost]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases a <;> rfl

-- `send` then `wins if`: the script sends one word and ends with a win.
example : Prog.advance (Prog.give true (Prog.winsIf True)) {} =
    PMF.pure ([encode true], .done true, {}) := by
  simp [Prog.advance, Prog.give, Prog.winsIf, PMF.pure_map]

-- A decision assumption's instance is the tuple of what the script sends.
example (m k q : ℕ) [NeZero q] :
    (ToyLWE m k q).problem = .decision ((match ToyLWE m k q with
      | .decision g => g true | .search _ => .done ()).instanceLaw)
      ((match ToyLWE m k q with | .decision g => g false | .search _ => .done ()).instanceLaw) :=
  rfl

/-- info: 'SigabaNeo.DSL.PrWinsLe.of_forall_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PrWinsLe.of_forall_inputs

end SigabaNeo.DSL.Tests
