import Lean
import SigabaNeo.Trusted.Growth
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Growth literals (docs/DSL.md, §4.3)

`growth(e)` is the `Growth` written as a function of the index `n`:

* `growth(n ^ a)`: the polynomial `n^a`, `⟨a, 0, 1⟩`;
* `growth(2 ^ x)` where `x` is a product of a rational constant, a power of `n` and a power of
  `log n` (each optional except the power of `n` or `log n`): `2^{c · n^d · (log₂ n)^e}`,
  `⟨c, d, e⟩`. Examples: `growth(2 ^ n)`, `growth(2 ^ (0.292 * n))`,
  `growth(2 ^ (1/2 * n ^ (1/3) * log n ^ (2/3)))`.

The side conditions of `Growth` are proved by `norm_num`; a literal that violates them does not
elaborate.
-/

namespace SigabaNeo.DSL

open Lean

/-- `growth(e)`: a `Growth` literal. -/
syntax (name := growthLit) "growth(" term ")" : term

namespace GrowthLit

/-- The factors of a product, parentheses removed. -/
partial def factors (t : Term) : Array Term :=
  match t with
  | `(($a)) => factors a
  | `($a * $b) => factors a ++ factors b
  | _ => #[t]

/-- `t` is the identifier `x`. -/
def isId (t : Term) (x : Name) : Bool := t.raw.isIdent && t.raw.getId.eraseMacroScopes == x

/-- `t` is `log n`. -/
def isLog (t : Term) : Bool :=
  match t with
  | `($f $a) => isId f `log && isId a `n
  | _ => false

/-- The exponent `(c, d, e)` of `x` in `2 ^ x`. -/
def exponent (x : Term) : MacroM (Term × Term × Term) := do
  let mut c : Array Term := #[]
  let mut d : Option Term := none
  let mut e : Option Term := none
  for f in factors x do
    let f := match f with
      | `(($a)) => a
      | _ => f
    if isId f `n then d := some (← `(1))
    else if isLog f then e := some (← `(1))
    else match f with
      | `($b ^ $k) =>
        if isId b `n then d := some k
        else if isLog b then e := some k
        else Macro.throwErrorAt f "expected `n ^ d` or `log n ^ e`"
      | _ => c := c.push f
  let cTerm ← if c.isEmpty then `(1) else c[1:].foldlM (fun acc f => `($acc * $f)) c[0]!
  return (cTerm, d.getD (← `(0)), e.getD (← `(0)))

end GrowthLit

macro_rules
  | `(growth($b ^ $x)) => do
    if GrowthLit.isId b `n then
      `((⟨($x : ℚ), 0, 1, by norm_num, by norm_num⟩ : SigabaNeo.Growth))
    else
      let (c, d, e) ← GrowthLit.exponent x
      `((⟨($c : ℚ), ($d : ℚ), ($e : ℚ), by norm_num, by norm_num⟩ : SigabaNeo.Growth))
  | `(growth($t)) => Macro.throwErrorAt t "expected `n ^ a` or `2 ^ (c * n ^ d * log n ^ e)`"

end SigabaNeo.DSL
