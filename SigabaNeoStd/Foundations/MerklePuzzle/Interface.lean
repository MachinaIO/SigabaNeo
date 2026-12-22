import SigabaNeoStd.Foundations.MerklePuzzle.BridgeAdmissible
import SigabaNeoStd.Foundations.MerklePuzzle.BridgeGames
import SigabaNeoStd.Foundations.MerklePuzzle.BridgeLazy

/-! # The interface of the `MerklePuzzle` submission

The statement a submission of `QuadraticKeyAgreement` (docs/DSL.md, §9.6) that uses
`RandomOracle quadraticTagLen` must prove, unfolded, and the intermediate statements that split
the proof into independent parts. All the slots (`M₁ M₂ St Key`) are fixed to `Bits`: every
output then decodes, so no honest algorithm faults.

**Unfolded requirements** (`correct_iff`, `secure_iff`, by `Iff.rfl`). With `O` the join of the
oracles used and `I` a family of implementations of `O`:

* `Correct`: `∀ κ, PrLe 3 (mismatchGame impl κ) (pw κ) (Ext.of O (I κ)) (1/2)`: every adversary
  machine; `KeyMismatch` never talks to the adversary, so its probability does not depend on it.
* `Secure`: `SearchHard 3 (Ext.advCost O) (recoveryGame impl) pw (Ext.of O ∘ I) growth(κ²)`.

**Routing.** All parties share one history of queries (`Ctx.extLog`). An algorithm's machine runs
through `Ext.runMachine false`: its channel `j` is `E.query false j`, so `Hash` (index `0`) is
answered by `I κ` from the history and recorded, while `Program` (index `1`, private) is answered
with the empty word and not recorded. The adversary has `1 + 2 + 0` channels: `0` for messages,
`1` (`Hash`) and `2` (`Program`) to the same `E.query false`, on the same history.

**The bridge.** `O.Holds I` gives `J` with `(RandomOracle _).Holds J` (`holds_join`), whose first
component is `Adv[Lazy] = 0` against **every strategy** (`AdvLeAll`, not only machines). A strategy
can run any oracle program `p` over the channels `Fin 2` by sending its `Hash` queries to the
game oracle `H` (`toStrategy`), so the law of `p` under `J` equals its law under the lazily
sampled `lazyImpl` (`ro_bridge`). No composed Turing machine is needed. Each game's event law is
first written as such a program (`mismatch_eventProb`, `recovery_eventProb`).

**Layout.** The definitions and the lemmas that follow from them alone are in `Games`; the
admissibility lemmas and `holds_join` in `BridgeAdmissible`; `mismatch_eventProb` and
`recovery_eventProb` in `BridgeGames`; `lazy_real`, `lazy_ideal`, `checked_bridge` and
`checked_eq` in `BridgeLazy`. This file assembles them: `ro_bridge`, then the requirements from
the lazy targets `CorrectTarget` and `SecureTarget`.
-/

namespace SigabaNeo.MerklePuzzle.Interface

open Cslib SigabaNeo SigabaNeo.DSL SigabaNeo.Foundations

/-- **The bridge.** Under `Random`, every oracle program has the law it has against the lazily
sampled oracle. -/
theorem ro_bridge {ℓ : ℕ → ℕ} {J : ℕ → OracleImpl 2} (hJ : (RandomOracle ℓ).Holds J)
    (κ : ℕ) (p : OProg Bool) :
    progProb (roExt (J κ)) p = progProb (roExt (lazyImpl ℓ κ)) p := by
  rw [← checked_eq hJ, checked_bridge hJ]

/-! ### The requirements from the lazily sampled oracle

What the probability analyses must prove, about the honest programs against `lazyImpl`. -/

/-- The lazy correctness target. -/
def CorrectTarget (impl : ImplFam) : Prop :=
  ∀ κ, progProb (roExt (lazyImpl quadraticTagLen κ)) (mismatchProg impl κ) ≤ 1 / 2

/-- The lazy security target: queries of `Hash` and `Program` charged `κ + |x|`. Proving it with
`A.cost` on the right (`HardGame`) suffices (`HardGame.withCost`). -/
def SecureTarget (impl : ImplFam) : Prop :=
  HardGameWith (fun κ => Ext.advCost O κ)
    (fun κ A => progProb (roExt (lazyImpl quadraticTagLen κ)) (recoveryProg impl A κ)) kappaSq

theorem correct_of_lazy (impl : ImplFam) (h : CorrectTarget impl) (I : ℕ → OracleImpl O.ops)
    (hI : O.Holds I) :
    ∀ κ, PrLe (1 + O.ops + 0) (mismatchGame impl κ) (pw κ) (Ext.of O (I κ)) (1 / 2) := by
  obtain ⟨J, hJ, hq⟩ := holds_join I hI
  intro κ A _
  rw [mismatch_eventProb, progProb_congr (hq κ), ro_bridge hJ]
  exact h κ

theorem secure_of_lazy (impl : ImplFam) (h : SecureTarget impl) (I : ℕ → OracleImpl O.ops)
    (hI : O.Holds I) :
    SearchHard (1 + O.ops + 0) (fun κ => Ext.advCost O κ) (recoveryGame impl) pw
      (fun κ => Ext.of O (I κ)) kappaSq := by
  obtain ⟨J, hJ, hq⟩ := holds_join I hI
  have he : (fun κ (A : Machine (1 + O.ops + 0)) =>
      eventGain (recoveryGame impl κ) (pw κ) (Ext.of O (I κ)) A) =
      fun κ A => progProb (roExt (lazyImpl quadraticTagLen κ)) (recoveryProg impl A κ) := by
    funext κ A
    simp only [eventGain, recovery_admissible impl κ A, ite_true]
    rw [recovery_eventProb, progProb_congr (hq κ), ro_bridge hJ]
  unfold SearchHard
  rw [he]
  exact h

/-- **The submission's `Spec`**, from the two lazy targets and the tight costs. -/
theorem spec_of_lazy (impl : ImplFam) (cost : KeyAgreement.Alg → CostRate)
    (hc : CorrectTarget impl) (hs : SecureTarget impl)
    (hcost : ∀ a, CostRate.Matches (fun κ => ((impl κ).machine a).executionCost (O.queryCost κ))
      (cost a)) :
    Spec P R (sub impl cost) :=
  (spec_iff impl cost).mpr
    ⟨fun I hI => ⟨correct_of_lazy impl hc I hI, secure_of_lazy impl hs I hI⟩, hcost⟩

end SigabaNeo.MerklePuzzle.Interface
