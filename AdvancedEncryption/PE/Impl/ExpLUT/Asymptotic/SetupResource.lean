import PE.Impl.ExpLUT.Asymptotic.FamilyPolynomial
import PE.Impl.ExpLUT.Prog.SetupConf
import PE.Impl.RingBTVW.FamilySetupCost

/-! # Polynomial growth of the setup clock formula -/

set_option maxHeartbeats 500000

namespace AdvancedEncryption.ExpLUT.Asymptotic

open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Tape.Sym
open Prog AdvancedEncryption.RingBTVW.Prog
open AdvancedEncryption.RingBTVW.Family (PolyEnv)

private theorem env {a b c d e f g : ℕ → ℕ} (ha : PolynomiallyBounded a)
    (hb : PolynomiallyBounded b) (hc : PolynomiallyBounded c) (hd : PolynomiallyBounded d)
    (he : PolynomiallyBounded e) (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolyEnv (fun n => SigabaNeo.Tape.Prog.SpecT.vars (a n) (b n) (c n) (d n) (e n) (f n) (g n)) :=
  .cons ha (.cons hb (.cons hc (.cons hd (.cons he (.cons hf (.cons hg .nil))))))

@[fun_prop] private theorem polynomial_ucT {a b c d : ℕ → ℕ} (ha : PolynomiallyBounded a)
    (hb : PolynomiallyBounded b) (hc : PolynomiallyBounded c) (hd : PolynomiallyBounded d) :
    PolynomiallyBounded (fun n => ucT (a n) (b n) (c n) (d n)) := by
  unfold ucT XProg.countT tCoin appT'
  fun_prop

theorem polynomial_setup_bound {N K mb S M : ℕ → ℕ}
    (hN : PolynomiallyBounded N) (hK : PolynomiallyBounded K) (hm : PolynomiallyBounded mb)
    (hS : PolynomiallyBounded S) (hM : PolynomiallyBounded M) :
    PolynomiallyBounded (fun n => setupTFn (N n) (K n) 22 (mb n) (bEntB (N n) (K n))
      (2^11) (S n) (M n)) := by
  have det : PolynomiallyBounded (fun n => detTn (N n) (K n) (mb n) (M n)) := by
    have a := (env hM hN hK (.const 1) hm hK (.const 0)).eval wMatM
    have b := (env hM hN hK (.const 0) (.const 0) (.const 0) (.const 0)).eval wGr
    unfold detTn
    exact (((PolynomiallyBounded.const 2).mul (hM.add (.const 1))).add (.const 3)).add
      ((((PolynomiallyBounded.const 2).mul hM).add (.const 3)).mul a |>.add
        ((((PolynomiallyBounded.const 2).mul hM).add (.const 3)).mul b))
  have templ : PolynomiallyBounded (fun n => tmplTn (N n) (K n) (mb n) (M n)) := by
    unfold tmplTn
    exp_poly
  have out : PolynomiallyBounded (fun n => outT (M n)) := by
    unfold outT mAll appT' frT'
    exp_poly
  have sample : PolynomiallyBounded (fun n => smpTn (N n) (K n) 22 (mb n) (bEntB (N n) (K n)) (S n)) := by
    unfold smpTn
    simp only [bEntB, bCoin, bZeros, Bnd.prim, Bnd.count, Bnd.seq, Nat.mul_zero, Nat.mul_one,
      Nat.add_zero, zero_add]
    unfold XProg.countT tCoin tBit
    repeat' first
      | with_reducible assumption
      | with_reducible exact PolynomiallyBounded.const _
      | with_reducible apply polynomial_ucT
      | with_reducible apply PolynomiallyBounded.add
      | with_reducible apply PolynomiallyBounded.mul
      | with_reducible apply PolynomiallyBounded.tsub
  unfold setupTFn
  exp_poly

end AdvancedEncryption.ExpLUT.Asymptotic
