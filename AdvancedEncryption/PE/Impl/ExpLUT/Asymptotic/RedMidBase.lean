import PE.Impl.ExpLUT.Asymptotic.RedMidRouting
import PE.Impl.ExpLUT.Asymptotic.RedMidWidths
import PE.Impl.ExpLUT.Asymptotic.ScaledRegisters
import PE.Impl.ExpLUT.Prog.RedKeyC3MT

/-! Choosing a common polynomial base for the packet and evaluator reference traces. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.MidCost
open Cslib SigabaNeo SigabaNeo.Tape
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.RedKeyMid
open AdvancedEncryption.ExpLUT.Prog.RedKeyC3M AdvancedEncryption.ExpLUT.Prog.RedKeyC4
open ResourceScale

noncomputable def headCap (n a b : ℕ) := KeyEval.budget (dims n) (capacity (dims n) a b)

noncomputable def base (n a b packet : ℕ) :=
  1+headCap n a b+packet+literalBudget n+(dims n).N+(dims n).K

theorem base_bounds (n a b packet : ℕ) :
    0 < base n a b packet ∧ headCap n a b ≤ base n a b packet ∧ packet ≤ base n a b packet ∧
      literalBudget n ≤ base n a b packet ∧ (dims n).N ≤ base n a b packet ∧ (dims n).K ≤ base n a b packet := by
  dsimp only [base]; omega

theorem saved_bound (n a b : ℕ) (i : Fin 247) : saved n a b i ≤ headCap n a b := by
  have hs := (KeyEval.budget_bounds (dims n) (capacity (dims n) a b)).1
  have ha : a ≤ capacity (dims n) a b := by dsimp only [capacity,templateCap]; omega
  have hb : b ≤ capacity (dims n) a b := by dsimp only [capacity,templateCap]; omega
  simp only [saved,headCap,Function.update_apply]
  split_ifs
  · exact le_rfl
  unfold out; split_ifs <;> first | exact hs | exact ha.trans hs | exact hb.trans hs | exact Nat.zero_le _

theorem input_registers (n a b packet : ℕ) :
    loadedRegs (saved n a b) ≤ bx (box (base n a b packet) m3In) := by
  let B := base n a b packet
  have pos : 0 < B := (base_bounds n a b packet).1
  have hcap : headCap n a b ≤ B := (base_bounds n a b packet).2.1
  have store (i) := (saved_bound n a b i).trans hcap
  have val0 : 64 < bx m3In 0 := by decide +kernel
  have val1 : 64 < bx m3In 1 := by decide +kernel
  have val2 : 64 < bx m3In 2 := by decide +kernel
  have valC : 64 < bx m3In rCs := by decide +kernel
  intro r
  rw [bx_box]
  by_cases h : r = 0
  · subst r; exact (store tSig).trans (base_le B _ pos val0)
  by_cases h' : r = 1
  · subst r; exact (store tCt).trans (base_le B _ pos val1)
  by_cases h'' : r = 2
  · subst r; exact (store tMpk).trans (base_le B _ pos val2)
  by_cases hc : r = rCs
  · subst r; exact (store tC).trans (base_le B _ pos valC)
  simp only [loadedRegs,Function.update_of_ne hc,Function.update_of_ne h'',Function.update_of_ne h',
    Function.update_of_ne h]
  exact Nat.zero_le _

theorem polynomial_base {a b packet : ℕ → ℕ} (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) (hp : PolynomiallyBounded packet) :
    PolynomiallyBounded (fun n => base n (a n) (b n) (packet n)) := by
  have hm := KeyEval.polynomial_budget (polynomial_capacity ha hb)
  exact (((((PolynomiallyBounded.const 1).add hm).add hp).add polynomial_literals).add
    polynomial_degree).add polynomial_modulusBits

end AdvancedEncryption.ExpLUT.Asymptotic.MidCost
