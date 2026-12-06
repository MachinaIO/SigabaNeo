import PE.Impl.ExpLUT.Asymptotic.KeyTapeBudget
import PE.Impl.ExpLUT.Prog.RedKeyMidCode

/-! Growing literals and compiled-code weights used by the simulated evaluator. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.MidCost
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.RedKeyMid

theorem viewFields (D : Dims) : nB D + RedKeyMid.nH D ≤ codecSize (mpkEnc D) := by
  have h := publicFieldLengths_sum D
  simp only [publicFieldLengths, List.sum_cons, List.sum_nil] at h
  unfold nB RedKeyMid.nH
  omega

noncomputable def literalBudget (n : ℕ) :=
  1 + codecSize (mpkEnc (dims n)) + 2^22*(dims n).mb + (dims n).mb

theorem polynomial_literals : PolynomiallyBounded literalBudget := by
  have hp : PolynomiallyBounded (fun n => codecSize (mpkEnc (dims n))) :=
    .mono_of_le (KeyEval.polynomial_budget (PolynomiallyBounded.const 0)) fun n => (KeyEval.budget_bounds _ 0).2.1
  exact (((PolynomiallyBounded.const 1).add hp).add ((PolynomiallyBounded.const (2^22)).mul polynomial_columns)).add polynomial_columns

theorem literals (n : ℕ) :
    nB (dims n) ≤ literalBudget n ∧ RedKeyMid.nH (dims n) ≤ literalBudget n ∧
    2^(dims n).b*(dims n).mb ≤ literalBudget n ∧ (dims n).mb ≤ literalBudget n := by
  have := viewFields (dims n)
  rw [show (dims n).b = 22 from rfl]; unfold literalBudget; omega

private theorem setupWeight (D : Dims) : codeWeight (setXC D) ≤
    6 + (3*nB D + 3*RedKeyMid.nH D + 6) + (3*(2^D.b*D.mb)+1) := by
  have h1 := weight_readFieldC 14 rxH (nB D) (RedKeyMid.nH D)
  have h2 := weight_natC rxTs rB1 (2^D.b*D.mb)
  unfold setXC
  simp only [show ∀ a b, codeWeight (.seq a b) = codeWeight a + codeWeight b from fun _ _ => rfl,
    show ∀ d s, codeWeight (.cp d s) = 1 from fun _ _ => rfl,
    show ∀ f a b, codeWeight (.eqb f a b) = 1 from fun _ _ _ => rfl]
  omega

private theorem keyWeight (D : Dims) : codeWeight (simKeyC D) ≤
    codeWeight seLoopKC + (3*D.mb+1+codeWeight sePostC) := by
  exact Nat.add_le_add_left (Nat.add_le_add_right (weight_natC seMb rBit1 D.mb) _) _

theorem polynomial_evaluator_weights :
    PolynomiallyBounded (fun n => codeWeight (simKeyC (dims n)) + codeWeight (setXC (dims n)) + codeWeight simXC) := by
  have l := polynomial_literals
  have t := (PolynomiallyBounded.const (codeWeight seLoopKC)).add
    (((PolynomiallyBounded.const 3).mul l |>.add (.const 1)).add (.const (codeWeight sePostC)))
  have c : PolynomiallyBounded (fun n => 6+(3*literalBudget n + 3*literalBudget n+6)+(3*literalBudget n+1)) := by exp_poly
  apply ((t.add c).add (.const (codeWeight simXC))).mono_of_le
  intro n
  obtain ⟨h1,h2,h3,h4⟩ := literals n
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · exact (keyWeight (dims n)).trans (by gcongr)
  · exact (setupWeight (dims n)).trans (by gcongr)

end AdvancedEncryption.ExpLUT.Asymptotic.MidCost
