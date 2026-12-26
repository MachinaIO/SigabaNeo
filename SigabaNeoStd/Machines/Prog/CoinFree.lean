import SigabaNeoStd.Machines.Prog.Det

/-!
# Coin-free tape programs

A program without `coin` (`Prog.CoinFree`) denotes the point mass at its pure semantics
`Prog.run p` (`Prog.law_eq_run_of_coinFree`), and leaves the tapes it never writes alone
(`Prog.run_eq_of_preserves`). This module depends only on the tape language and its compiler.
-/

namespace SigabaNeo.Tape

open Cslib

variable {k : ℕ}

/-! ### Coin-free programs -/

namespace Prog

/-- No coin. -/
def coinFreeB : Prog k → Bool
  | prim _ => true
  | coin _ => false
  | seq p q => p.coinFreeB && q.coinFreeB
  | ifBlank _ p q => p.coinFreeB && q.coinFreeB
  | ifBit _ p q => p.coinFreeB && q.coinFreeB
  | loop _ body => body.coinFreeB

/-- `p` uses no coin. -/
def CoinFree (p : Prog k) : Prop := p.coinFreeB = true

/-- A coin-free program denotes its pure semantics. -/
theorem denote_eq_run_of_coinFree : ∀ (p : Prog k), p.CoinFree → ∀ s, p.denote s = pure (p.run s)
  | prim p, _, s => rfl
  | coin i, h, s => absurd h (by simp [CoinFree, coinFreeB])
  | seq p q, h, s => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    rw [denote, denote_eq_run_of_coinFree p h.1, pure_bind, denote_eq_run_of_coinFree q h.2]; rfl
  | ifBlank i p q, h, s => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    rw [denote, run, denote_eq_run_of_coinFree p h.1, denote_eq_run_of_coinFree q h.2]
    split_ifs <;> rfl
  | ifBit i p q, h, s => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    rw [denote, run, denote_eq_run_of_coinFree p h.1, denote_eq_run_of_coinFree q h.2]
    simp only [head?_eq_some_true]
    split_ifs <;> rfl
  | loop i body, h, s => by
    have hb : body.CoinFree := h
    rw [denote, run]
    have : (fun t => denote body (tailAt i t)) = fun t => pure (run body (tailAt i t)) :=
      funext fun t => denote_eq_run_of_coinFree body hb _
    rw [this]
    exact iterate_pure (fun t => run body (tailAt i t)) _ s

/-- **The law of a coin-free program** is the point mass at its pure semantics. -/
theorem law_eq_run_of_coinFree (p : Prog k) (hp : p.CoinFree) (s : Store k) :
    p.law s = PMF.pure (p.run s) := by
  rw [law, denote_eq_run_of_coinFree p hp s, ProbComp.eval_pure]

/-- A coin-free program leaves the tapes it never writes alone. -/
theorem run_eq_of_preserves (p : Prog k) (hc : p.CoinFree) {i : Fin k} (hp : p.Preserves i)
    (s : Store k) : run p s i = s i :=
  preserves_spec i p hp s _ (by rw [law_eq_run_of_coinFree p hc s]; simp)

end Prog

end SigabaNeo.Tape
