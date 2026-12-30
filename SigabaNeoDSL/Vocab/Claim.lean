import SigabaNeoDSL.Vocab.Call
import SigabaNeo.Trusted.Assumption

/-!
# Claims (docs/DSL.md, §5)

The claims a requirement (or an oracle's property) states about games, for scripts run against
adversaries with `ops` channels (channel `0` for messages, then the submission's oracles, then the
game oracles) and with the submission's oracles `E` (at each index `κ`, `E κ`). Every claim speaks
only about **admissible** adversaries (`Prog.Admissible`: with probability `1`, no `require`
fails; for a distinguishing game, on both values of its `Bool`).

`G` is an event game (`Prog Bool`), `G'` a distinguishing game (`Bool → Prog Unit`); `Pr[G]` is the
probability of the event, `Adv[G']` the advantage `|Pr[A says true ∣ G' true] − Pr[A says true ∣
G' false]|`.

| Claim | Definition |
| --- | --- |
| `Pr[G] ≤ ε` | `PrLe`: at every `κ`, every admissible machine |
| `Pr[G] ≤ 1 / t` | `PrLeInv`: for every `ε > 0`, on all large `κ`, `Pr[G] ≤ 1 / 2^{(c-ε)…}` |
| `Adv[G'] ≤ ε` | `AdvLe`: at every `κ`, every admissible machine |
| `SearchHard G at t` (`cost ≳ t · Pr[G]`) | `SearchHard`: the core's `HardGameWith` with gain `Pr[G]` |
| `DecisionHard G' at t` (`cost ≳ t · Adv[G']²`) | `DecisionHard`: gain the squared advantage |
| `∃ M within s, claim` | `WithinCost M c s`: the machines' cost grows at most like `s` |

In the asymptotic forms an inadmissible adversary has gain `0`, and the adversary's cost includes
its queries to the submission's oracles (`c κ`, `Ext.advCost`). Statistical oracle properties
quantify over **every strategy** (`PrLeAll`, `AdvLeAll`). A `DecisionHard` property quantifies
over machines with access only to the game's messages and game oracles.
-/

namespace SigabaNeo.DSL

open Classical Filter

variable {ops : ℕ}

/-- The adversary is admissible on both values of a distinguishing game. -/
def DistAdmissible (g : Bool → Prog Unit) (input : Bits) (A : Program ops) (E : Ext := {}) :
    Prop :=
  (g true).Admissible input A E ∧ (g false).Admissible input A E

/-- The advantage of `A` in a distinguishing game (signed). -/
noncomputable def advantage (g : Bool → Prog Unit) (input : Bits) (A : Program ops)
    (E : Ext := {}) : ℝ :=
  Prog.guessProb g input A true E - Prog.guessProb g input A false E

/-- `Pr[G] ≤ ε` at one index. -/
def PrLe (ops : ℕ) (g : Prog Bool) (input : Bits) (E : Ext) (ε : ℝ) : Prop :=
  ∀ A : Program ops, g.Admissible input A E → g.eventProb input A E ≤ ε

/-- `Adv[G'] ≤ ε` at one index. -/
def AdvLe (ops : ℕ) (g : Bool → Prog Unit) (input : Bits) (E : Ext) (ε : ℝ) : Prop :=
  ∀ A : Program ops, DistAdmissible g input A E → |advantage g input A E| ≤ ε

/-- `Pr[G] ≤ 1 / t`: for every `ε > 0`, on all large `κ`, every admissible machine's probability
is at most `1 / 2^{(c - ε)·κ^d·log^e κ}`. -/
def PrLeInv (ops : ℕ) (g : ℕ → Prog Bool) (input : ℕ → Bits) (E : ℕ → Ext) (t : Size .bound) :
    Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ κ in atTop, PrLe ops (g κ) (input κ) (E κ) (1 / t.bound (-ε) κ)

/-- The gain of `A` in an event game: the probability of the event, `0` if `A` is not admissible. -/
noncomputable def eventGain (g : Prog Bool) (input : Bits) (E : Ext) (A : Program ops) : ℝ :=
  if g.Admissible input A E then g.eventProb input A E else 0

/-- The gain of `A` in a distinguishing game: its squared advantage, `0` if it is not
admissible. -/
noncomputable def advGain (g : Bool → Prog Unit) (input : Bits) (E : Ext) (A : Program ops) : ℝ :=
  if DistAdmissible g input A E then advantage g input A E ^ 2 else 0

/-- `SearchHard G at t`: `cost A ≳ t · Pr[G]`, the adversary's queries to the submission's oracles
charged by `c`. -/
def SearchHard (ops : ℕ) (c : ℕ → Fin ops × Bits → ℕ) (g : ℕ → Prog Bool) (input : ℕ → Bits)
    (E : ℕ → Ext) (t : Size .bound) : Prop :=
  HardGameWith c (fun κ A => eventGain (g κ) (input κ) (E κ) A) t

/-- `DecisionHard G' at t`: `cost A ≳ t · Adv[G']²`. -/
def DecisionHard (ops : ℕ) (c : ℕ → Fin ops × Bits → ℕ) (g : ℕ → Bool → Prog Unit)
    (input : ℕ → Bits) (E : ℕ → Ext) (t : Size .bound) : Prop :=
  HardGameWith c (fun κ A => advGain (g κ) (input κ) (E κ) A) t

/-- An existentially quantified family of machines costs at most `s`: for every `ε > 0`, on all
large `κ`, its cost (queries charged by `c`) is at most `2^{(s.c+ε)·…}`. -/
def WithinCost (M : ℕ → Program ops) (c : ℕ → Fin ops × Bits → ℕ) (s : Size .bound) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ κ in atTop, ((M κ).costWith (c κ) : ℝ) ≤ s.bound ε κ

/-! ### Claims against every strategy (statistical oracle properties) -/

/-- The strategy is admissible for the script. -/
def Prog.AdmissibleS {α : Type} (g : Prog α) (input : Bits) (S : Strategy ops) (E : Ext) : Prop :=
  ∀ r ∈ (g.runStrategy input S E).support, r.violated = false

/-- The advantage of a strategy in a distinguishing game. -/
noncomputable def advantageS (g : Bool → Prog Unit) (input : Bits) (S : Strategy ops) (E : Ext) :
    ℝ :=
  prob ((g true).runStrategy input S E) (Result.guess true) -
    prob ((g false).runStrategy input S E) (Result.guess false)

/-- `Pr[G] ≤ ε` against every admissible strategy. -/
def PrLeAll (ops : ℕ) (g : Prog Bool) (input : Bits) (E : Ext) (ε : ℝ) : Prop :=
  ∀ S : Strategy ops, g.AdmissibleS input S E →
    prob (g.runStrategy input S E) Result.event ≤ ε

/-- `Adv[G'] ≤ ε` against every admissible strategy. -/
def AdvLeAll (ops : ℕ) (g : Bool → Prog Unit) (input : Bits) (E : Ext) (ε : ℝ) : Prop :=
  ∀ S : Strategy ops, (g true).AdmissibleS input S E → (g false).AdmissibleS input S E →
    |advantageS g input S E| ≤ ε

end SigabaNeo.DSL
