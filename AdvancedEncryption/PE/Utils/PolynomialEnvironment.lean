import SigabaNeoStd.Machines.Prog.AbsBound
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-! Polynomial environments for the symbolic cost formulas used by both PE families. -/

namespace AdvancedEncryption.PE

open Cslib SigabaNeo.Tape.Sym

@[fun_prop] theorem polynomial_succ {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    PolynomiallyBounded (fun n => (f n).succ) := hf.add (.const 1)

/-- Coefficients of a fixed symbolic resource polynomial may be queried at any list of
polynomially bounded parameter functions. -/
inductive PolyEnv : (ℕ → List ℕ) → Prop
  | nil : PolyEnv (fun _ => [])
  | cons {f ρ} : PolynomiallyBounded f → PolyEnv ρ → PolyEnv (fun n => f n :: ρ n)

theorem PolyEnv.head {ρ} (h : PolyEnv ρ) : PolynomiallyBounded (fun n => (ρ n).headD 0) := by
  cases h with
  | nil => exact .const _
  | cons h _ => exact h

theorem PolyEnv.tail {ρ} (h : PolyEnv ρ) : PolyEnv (fun n => (ρ n).tail) := by
  cases h with
  | nil => exact .nil
  | cons _ h => exact h

theorem PolyEnv.monomial {ρ} (h : PolyEnv ρ) (m : Mono) :
    PolynomiallyBounded (fun n => mEval (ρ n) m) := by
  induction m generalizing ρ with
  | nil => exact .const _
  | cons x xs ih => exact (h.head.pow x).mul (ih h.tail)

@[fun_prop] theorem PolyEnv.eval {ρ} (h : PolyEnv ρ) (p : Poly) :
    PolynomiallyBounded (fun n => pEval (ρ n) p) := by
  induction p with
  | nil => exact .const _
  | cons a p ih => exact ((PolynomiallyBounded.const a.2).mul (h.monomial a.1)).add ih

end AdvancedEncryption.PE
