import SigabaNeo.Trusted.Oracle
import CslibFrontier.Probability.PMF.Uniform

/-!
# Oracle models for `sigaba model claim`

`randomOracle D C dec enc` is the random-oracle model with one oracle: a uniformly random function
`H : D → C`, sampled once and shared by the challenger and the attacker. A query word `w` is read
as the point `dec w` and answered with `enc (H (dec w))`. The model is labelled well studied.
-/

namespace SigabaNeo.DSL

open Cslib

/-- The random-oracle model on `D → C` (docs/DSL.md, §6.3). -/
noncomputable abbrev randomOracle (D C : Type) [Fintype D] [DecidableEq D] [Fintype C] [Nonempty C]
    (dec : List Bool → D) (enc : C → List Bool) : OracleModel 1 where
  State := D → C
  initial := Probability.PMF.uniformOfFintype _
  handle q f := (PMF.pure (enc (f (dec q.2)))).map (·, f)
  label := .wellStudied

end SigabaNeo.DSL
