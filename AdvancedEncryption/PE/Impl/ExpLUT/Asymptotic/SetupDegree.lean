import PE.Impl.ExpLUT.Asymptotic.SetupResource
import SigabaNeoStd.Machines.Prog.FamilyCost

/-! A degree certificate for the clock and transition table of the compiled Setup. -/

namespace AdvancedEncryption.ExpLUT.Asymptotic

open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Tape.Sym
open Prog AdvancedEncryption.RingBTVW.Prog

set_option maxHeartbeats 4500000
set_option maxRecDepth 10000

/-- Infer a degree from the displayed arithmetic without unfolding machine definitions. -/
macro "setup_poly_cost" : tactic =>
  `(tactic| repeat' first
    | with_reducible assumption
    | with_reducible exact PolyCost.const _
    | with_reducible apply PolyCost.add
    | with_reducible apply PolyCost.mul
    | with_reducible apply PolyCost.pow
    | with_reducible apply PolyCost.sub)

private theorem uc_degree {N K m S : ℕ → ℕ} (hN : PolyCost N 2) (hK : PolyCost K 1)
    (hm : PolyCost m 3) (hs : PolyCost S 6) :
    PolyCost (fun n => ucT (N n) (K n) (m n) (S n)) 12 := by
  unfold ucT XProg.countT tCoin appT'
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one]
  apply PolyCost.weaken
  · setup_poly_cost
  · decide

theorem setup_bound_degree {N K mb S M : ℕ → ℕ}
    (hN : PolyCost N 2) (hK : PolyCost K 1) (hm : PolyCost mb 3)
    (hs : PolyCost S 6) (hM : PolyCost M 7) :
    PolyCost (fun n => setupTFn (N n) (K n) 22 (mb n) (bEntB (N n) (K n))
      (2^11) (S n) (M n)) 17 := by
  have det : PolyCost (fun n => detTn (N n) (K n) (mb n) (M n)) 17 := by
    unfold detTn
    simp only [wMatM,wGr,pEval,mEval,SigabaNeo.Tape.Prog.SpecT.vars,List.headD_cons,
      List.tail_cons,pow_zero,pow_one,one_mul,mul_one,add_zero]
    apply PolyCost.weaken
    · setup_poly_cost
    · decide
  have tmpl : PolyCost (fun n => tmplTn (N n) (K n) (mb n) (M n)) 11 := by
    unfold tmplTn
    apply PolyCost.weaken
    · setup_poly_cost
    · decide
  have out : PolyCost (fun n => outT (M n)) 14 := by
    unfold outT mAll appT' frT'
    apply PolyCost.weaken
    · setup_poly_cost
    · decide
  have sample : PolyCost (fun n => smpTn (N n) (K n) 22 (mb n) (bEntB (N n) (K n)) (S n)) 17 := by
    unfold smpTn
    simp only [bEntB,bCoin,bZeros,Bnd.prim,Bnd.count,Bnd.seq,Nat.mul_zero,Nat.mul_one,
      Nat.add_zero,zero_add]
    unfold XProg.countT tCoin tBit
    apply PolyCost.weaken
    · repeat' first
        | with_reducible assumption
        | with_reducible exact PolyCost.const _
        | with_reducible apply PolyCost.add
        | with_reducible apply PolyCost.mul
        | with_reducible apply PolyCost.sub
        | (apply uc_degree <;> apply PolyCost.weaken <;> first | decide | solve | setup_poly_cost)
    · decide
  unfold setupTFn
  apply PolyCost.weaken
  · setup_poly_cost
  · decide

end AdvancedEncryption.ExpLUT.Asymptotic
