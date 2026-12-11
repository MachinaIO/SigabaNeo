import SigabaNeoDSL.Vocab.Call
import SigabaNeo.Trusted.Assumption

/-!
# Requirements (docs/DSL.md, §4)

The four forms a requirement takes, for scripts run against machines with `ops` oracle channels
(channel `0` for messages, one per oracle). Every form speaks only about **admissible**
adversaries (`Prog.Admissible`: with probability `1`, no `require` fails; for a guessing game, in
both worlds).

| Form | Meaning |
| --- | --- |
| `PrWinsLe g input ε` | every admissible `A` wins with probability at most `ε` |
| `PrGuessLe g input ε` | every admissible `A` has advantage `|Pr[real ∣ real] − Pr[real ∣ ideal]| ≤ ε` |
| `WinsAt g input t` | the core's `HardGame` with gain `Pr[A wins]` |
| `IndistAt g input t` | the core's `HardGame` with gain the squared advantage |

An inadmissible adversary has gain `0` in the asymptotic forms, so `HardGame`'s quantifier over all
machines ranges over the admissible ones. The ε-slack and "for all large `n`" of the asymptotic
forms are `HardGame`'s, stated once in the core.
-/

namespace SigabaNeo.DSL

open Classical

variable {ops : ℕ}

/-- The adversary is admissible in both worlds of a guessing game. -/
def GuessAdmissible (g : Bool → Prog Unit) (input : Word) (A : Machine ops) : Prop :=
  (g true).Admissible input A ∧ (g false).Admissible input A

/-- The advantage of `A` in a guessing game. -/
noncomputable def advantage (g : Bool → Prog Unit) (input : Word) (A : Machine ops) : ℝ :=
  Prog.guessProb g input A true - Prog.guessProb g input A false

/-- Statistical winning bound at one index. -/
def PrWinsLe (ops : ℕ) (g : Prog Bool) (input : Word) (ε : ℝ) : Prop :=
  ∀ A : Machine ops, g.Admissible input A → g.winProb input A ≤ ε

/-- Statistical indistinguishability at one index. -/
def PrGuessLe (ops : ℕ) (g : Bool → Prog Unit) (input : Word) (ε : ℝ) : Prop :=
  ∀ A : Machine ops, GuessAdmissible g input A → |advantage g input A| ≤ ε

/-- The gain of `A` in a winning game: its winning probability, `0` if it is not admissible. -/
noncomputable def winGain (g : Prog Bool) (input : Word) (A : Machine ops) : ℝ :=
  if g.Admissible input A then g.winProb input A else 0

/-- The gain of `A` in a guessing game: its squared advantage, `0` if it is not admissible. -/
noncomputable def guessGain (g : Bool → Prog Unit) (input : Word) (A : Machine ops) : ℝ :=
  if GuessAdmissible g input A then advantage g input A ^ 2 else 0

/-- Winning is hard at growth `t`: `cost A ≳ 2^{t(n)} · Pr[A wins]`. -/
def WinsAt (ops : ℕ) (g : ℕ → Prog Bool) (input : ℕ → Word) (t : Growth) : Prop :=
  HardGame (ops := ops) (fun n A => winGain (g n) (input n) A) t

/-- Indistinguishability at growth `t`: `cost A ≳ 2^{t(n)} · advantage²`. -/
def IndistAt (ops : ℕ) (g : ℕ → Bool → Prog Unit) (input : ℕ → Word) (t : Growth) : Prop :=
  HardGame (ops := ops) (fun n A => guessGain (g n) (input n) A) t

end SigabaNeo.DSL
