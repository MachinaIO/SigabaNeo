import PE.ExpLUT.Practical.FastWords.Factor

namespace AdvancedEncryption.ExpLUT.Practical.FastWords
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open FastTransform
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
/-- The current column is divided before the trailing block is touched.
The strict upper triangle is never read, so its content is unconstrained. -/
def divided (X : MatC (n+1)) (i : Fin n) :=
  (X i.succ 0).over (X 0 0).re

def rankOne (X : MatC (n+1)) (i j : Fin n) :=
  let v := (divided X i).scale (X 0 0).re
  (X i.succ j.succ).minus (v.times (divided X j).star)

def trailing (X : MatC (n+1)) : MatC n :=
  fun i j => let z := rankOne X i j; if i = j then realC z.re else z

def inPlace : {n : ℕ} → MatC n → MatC n
  | 0,_ => Fin.elim0
  | _+1,X =>
    let t := inPlace (trailing X)
    Fin.cons (Fin.cons (X 0 0) (fun _ => c0))
      (fun i => Fin.cons (divided X i) (t i))

def loopOK : {n : ℕ} → MatC n → Prop
  | 0,_ => True
  | _+1,X => (X 0 0).re.positive ∧ (∀ i, (divided X i).valid) ∧
    (∀ i j, j ≤ i → (rankOne X i j).valid) ∧ loopOK (trailing X)

theorem trailing_eq (X : MatC (n+1)) : trailing X = next X := by
  funext i j
  simp only [trailing,rankOne,divided,next,body,vector,Fin.cons_succ,pivotQ]

theorem loop_ok {X : MatC n} (h : AllSteps X) : loopOK X := by
  induction n with
  | zero => exact trivial
  | succ n ih =>
    rw [loopOK,trailing_eq]
    rw [AllSteps] at h
    refine ⟨h.1.1,?_,?_,ih h.2⟩
    · intro i;simpa only [vector,Fin.cons_succ,pivotQ,divided] using h.1.2.1 i.succ
    · intro i j hji
      simpa only [body,vector,Fin.cons_succ,pivotQ,rankOne,divided] using h.1.2.2 i j hji

theorem diagonal_loop (X : MatC n) (i : Fin n) :
    (inPlace X i i).re = (eliminate X).diag i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [inPlace,eliminate,trailing_eq]
    cases i using Fin.cases
    · simp only [Fin.cons_zero,pivotQ]
    · simp only [Fin.cons_succ,ih]

theorem off_loop (X : MatC n) (i j : Fin n) (h : i ≠ j) :
    inPlace X i j = (eliminate X).cols j i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [inPlace,eliminate,trailing_eq]
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact False.elim (h rfl)
    · simp only [Fin.cons_zero,Fin.cons_succ]
    · simp only [Fin.cons_zero,Fin.cons_succ,vector,pivotQ,divided]
    · simp only [Fin.cons_succ]; exact ih _ _ _ (fun e => h (congrArg Fin.succ e))

def factorLoop (X : MatC n) (i j : Fin n) :=
  let a := inPlace X
  let rootD := (a j j).re.sqrt
  if i = j then realC rootD else (a i j).scale rootD

theorem factor_loop (X : MatC n) : factorLoop X = post (eliminate X) := by
  funext i j
  simp only [factorLoop,post,diagonal_loop]
  by_cases h : i = j
  · simp only [h,ite_true]
  · rw [off_loop X i j h]

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
