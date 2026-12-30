import Lean
import SigabaNeo.Trusted.Size.Bound
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Resource bounds and parameter substitutions (docs/DSL.md, §2.3, §9.3)

`growth(e)` is a `Size .bound` written as a function of the security parameter `κ`:

* `growth(κ ^ a)`: the polynomial `κ^a`, `Size.polynomial a ha`;
* `growth(2 ^ x)` where `x` is a product of a rational constant, a power of `κ` and a power of
  `log κ` (each optional except the power of `κ` or `log κ`): `2^{c · κ^d · (log₂ κ)^e}`,
  `Size.exponential c d e hc hg`. Examples: `growth(2 ^ κ)`, `growth(2 ^ (0.292 * κ))`,
  `growth(2 ^ (1/2 * κ ^ (1/3) * log κ ^ (2/3)))`.

`size(e)` is the size `α · κ^k · (log₂ κ)^m` at which a premise uses an assumption (a `Subst`),
`e` a product of a rational constant, a power of `κ` and a power of `log κ`: `size(κ)`,
`size(2 * κ)`, `size(κ ^ 2 * log κ)`.

The side conditions are proved by `norm_num`; a literal that violates them does not elaborate.
-/

namespace SigabaNeo.DSL

open Lean

/-- `growth(e)`: a `Size .bound` literal. -/
syntax (name := growthLit) "growth(" term ")" : term

namespace SizeLit

/-- The factors of a product, parentheses removed. -/
partial def factors (t : Term) : Array Term :=
  match t with
  | `(($a)) => factors a
  | `($a * $b) => factors a ++ factors b
  | _ => #[t]

/-- `t` is the identifier `x`. -/
def isId (t : Term) (x : Name) : Bool := t.raw.isIdent && t.raw.getId.eraseMacroScopes == x

/-- `t` is `log κ`. -/
def isLog (t : Term) : Bool :=
  match t with
  | `($f $a) => isId f `log && isId a `κ
  | _ => false

/-- The exponent `(c, d, e)` of `x` in `2 ^ x`. -/
def exponent (x : Term) : MacroM (Term × Term × Term) := do
  let mut c : Array Term := #[]
  let mut d : Option Term := none
  let mut e : Option Term := none
  let accumulate (prev : Option Term) (k : Term) : MacroM (Option Term) := do
    match prev with
    | none => pure (some k)
    | some t => return some (← `(($t : ℚ) + ($k : ℚ)))
  for f in factors x do
    let f := match f with
      | `(($a)) => a
      | _ => f
    if isId f `κ then d ← accumulate d (← `(1))
    else if isLog f then e ← accumulate e (← `(1))
    else match f with
      | `($b ^ $k) =>
        if isId b `κ then d ← accumulate d k
        else if isLog b then e ← accumulate e k
        else Macro.throwErrorAt f "expected `κ ^ d` or `log κ ^ e`"
      | _ => c := c.push f
  let cTerm ← if c.isEmpty then `(1) else c[1:].foldlM (fun acc f => `($acc * $f)) c[0]!
  return (cTerm, d.getD (← `(0)), e.getD (← `(0)))

end SizeLit

macro_rules
  | `(growth($b ^ $x)) => do
    if SizeLit.isId b `κ then
      `(SigabaNeo.Size.polynomial ($x : ℚ) (by norm_num))
    else
      unless b.raw.isNatLit? == some 2 do
        Macro.throwErrorAt b "expected κ or base 2 for a resource bound"
      let (c, d, e) ← SizeLit.exponent x
      `(SigabaNeo.Size.exponential ($c : ℚ) ($d : ℚ) ($e : ℚ) (by norm_num) (by norm_num))
  | `(growth($t)) => Macro.throwErrorAt t "expected `κ ^ a` or `2 ^ (c * κ ^ d * log κ ^ e)`"

/-- `size(e)`: a `Subst` literal. -/
syntax (name := sizeLit) "size(" term ")" : term

macro_rules
  | `(size($x)) => do
    let (c, d, e) ← SizeLit.exponent x
    `((⟨($c : ℚ), ($d : ℚ), ($e : ℚ), by norm_num, by norm_num⟩ : SigabaNeo.Subst))

end SigabaNeo.DSL
