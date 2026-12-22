import PE.ExpLUT.Practical.IR.WordScalar

/-! A componentwise interpretation of integer complex products, including truncation before the real and imaginary sums. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Word
open _root_.ExpLUT.LDL

structure Aligned (z : C) (a : IntegerLDL.Pair) : Prop where
  re : Scalar z.re a.re
  im : Scalar z.im a.im

def numbers (z : C) : IntegerLDL.Pair := ⟨z.re.num,z.im.num⟩

variable {z w u : C} {a b c : IntegerLDL.Pair} {q : Q} {d : ℤ}

theorem aligned_zero : Aligned czero ⟨0,0⟩ := ⟨zero_scalar,zero_scalar⟩

theorem numbers_aligned (z : C) : Aligned z (numbers z) := ⟨self _,self _⟩

theorem Aligned.exact (h : Aligned z a) (ok : z.valid) : numbers z = a := by
  simp only [C.valid,Bool.and_eq_true,Bool.not_eq_true'] at ok
  rw [numbers,h.re ok.1,h.im ok.2]

theorem Aligned.adj (h : Aligned z a) :
    Aligned z.conj (IntegerLDL.adj a) := ⟨h.re,h.im.neg⟩

theorem Aligned.real (h : Aligned z a) : Aligned (diagonal z) ⟨a.re,0⟩ :=
  ⟨h.re,zero_scalar⟩

theorem Aligned.quotient (h : Aligned z a) (k : Scalar q d) :
    Aligned (_root_.ExpLUT.LDL.quotient z q) (IntegerLDL.divide 64 a d) :=
  ⟨h.re.div k,h.im.div k⟩

theorem Aligned.scale (h : Aligned z a) (k : Scalar q d) :
    Aligned (times z q) (IntegerLDL.scale 64 a d) := ⟨h.re.mul k,h.im.mul k⟩

theorem Aligned.product (h : Aligned z a) (k : Aligned w b) :
    Aligned (value (_root_.ExpLUT.LDL.product z w)) (IntegerLDL.times 64 a b) :=
  ⟨(h.re.mul k.re).sub (h.im.mul k.im),(h.re.mul k.im).add (h.im.mul k.re)⟩

theorem Aligned.minus (h : Aligned z a) (k : Aligned w b) :
    Aligned (value (component .minus z w)) (IntegerLDL.sub a b) :=
  ⟨h.re.sub k.re,h.im.sub k.im⟩

theorem Aligned.plus (h : Aligned z a) (k : Aligned w b) :
    Aligned (value (component .plus z w)) ⟨a.re+b.re,a.im+b.im⟩ :=
  ⟨h.re.add k.re,h.im.add k.im⟩

theorem Aligned.correct (h : Aligned z a) (k : Aligned w b) (l : Aligned u c) :
    Aligned (correction z w u) (IntegerLDL.sub a (IntegerLDL.times 64 b (IntegerLDL.adj c))) :=
  h.minus (k.product l.adj)

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
