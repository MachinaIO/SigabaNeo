import PE.ExpLUT.Practical.CircuitFast.Expressions

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast.Emit
open Std Std.Tactic.BVDecide
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
variable {m n d w : ℕ}
open FastTransform
variable (σ : BVExpr.Assignment)

def ZExpr.mul64 (x y : ZExpr) : ZExpr := (x.prod y).quot (.lit (2^64))
def ZExpr.div64 (x y : ZExpr) : ZExpr := (x.prod (.lit (2^64))).quot y

structure Pair where
  re : ZExpr
  im : ZExpr

namespace Pair
def read (x : Pair) : WordC := ⟨x.re.value σ,x.im.value σ⟩
def constant (x : WordC) : Pair := ⟨.lit x.re,.lit x.im⟩
def plus (x y : Pair) : Pair := ⟨x.re.plus y.re,x.im.plus y.im⟩
def minus (x y : Pair) : Pair := ⟨x.re.minus y.re,x.im.minus y.im⟩
def scale (x : Pair) (a : ZExpr) : Pair := ⟨x.re.mul64 a,x.im.mul64 a⟩
def divide (x : Pair) (a : ZExpr) : Pair := ⟨x.re.div64 a,x.im.div64 a⟩
def times (x y : Pair) : Pair :=
  ⟨(x.re.mul64 y.re).minus (x.im.mul64 y.im),(x.re.mul64 y.im).plus (x.im.mul64 y.re)⟩
def adj (x : Pair) : Pair := ⟨x.re,(ZExpr.lit 0).minus x.im⟩
def real (x : ZExpr) : Pair := ⟨x,.lit 0⟩

open ZExpr
variable (x y : Pair)
theorem constant_ok (a : WordC) : read σ (constant a) = a := by simp [read,constant,lit_ok]
theorem real_ok (z : ZExpr) : read σ (real z) = ⟨z.value σ,0⟩ := by simp [read,real,lit_ok]
theorem plus_ok : read σ (x.plus y) = plusC (read σ x) (read σ y) := by
  simp only [read,plus,ZExpr.plus_ok,plusC]
theorem minus_ok : read σ (x.minus y) = IntegerLDL.sub (read σ x) (read σ y) := by
  simp only [read,minus,ZExpr.minus_ok,IntegerLDL.sub]
theorem times_ok : read σ (x.times y) = FastTransform.cmul (read σ x) (read σ y) := by
  simp only [read,times,mul64,ZExpr.minus_ok,ZExpr.plus_ok,prod_ok,quot_ok,lit_ok]
  rfl
theorem scale_ok (a : ZExpr) : read σ (x.scale a) = IntegerLDL.scale 64 (read σ x) (a.value σ) := by
  simp only [read,scale,mul64,prod_ok,quot_ok,lit_ok]
  rfl
theorem divide_ok (a : ZExpr) : read σ (x.divide a) = IntegerLDL.divide 64 (read σ x) (a.value σ) := by
  simp only [read,divide,div64,prod_ok,quot_ok,lit_ok]
  rfl
theorem adj_ok : read σ x.adj = IntegerLDL.adj (read σ x) := by
  simp [read,adj,IntegerLDL.adj,ZExpr.minus_ok,lit_ok]
end Pair

def readVec (x : Fin n → Pair) := fun i => Pair.read σ (x i)
def get (x : Fin n → Pair) (i : ℕ) : Pair :=
  if h : i < n then x ⟨i,h⟩ else Pair.constant ⟨0,0⟩

theorem get_ok (x : Fin n → Pair) (i : ℕ) : Pair.read σ (get x i) = rawRead (readVec σ x) i := by
  unfold get rawRead
  split
  · rfl
  · exact Pair.constant_ok _ _

end
end ExpLUTSaved.KeyNet.Fast.Emit
