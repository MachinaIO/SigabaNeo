import PE.ExpLUT.Practical.IR.WordBinary

/-! Lift complex primitives and the complete signed Schur expression to the PEIR interpreter. -/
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

open FixedPoint FastTransform


structure Twins (z : C) (w : FastWords.C) : Prop where
  re : Lift z.re w.re
  im : Lift z.im w.im

variable {z w u : C} {x y v : FastWords.C} {q : Q} {d : FastWords.Q}

theorem Twins.valid (h : Twins z x) (hx : x.valid) : z.valid := by
  simp only [C.valid,(h.re hx.1).1,(h.im hx.2).1]; rfl

theorem twin_zero : Twins czero FastWords.c0 := ⟨lift_zero,lift_zero⟩

theorem Twins.adj (h : Twins z x) : Twins z.conj x.star := ⟨h.re,h.im.neg⟩

theorem Twins.real (h : Twins z x) : Twins (diagonal z) (FastWords.realC x.re) :=
  ⟨h.re,lift_zero⟩

theorem Twins.quot (h : Twins z x) (q' : Lift q d) : Twins (quotient z q) (x.over d) :=
  ⟨h.re.over q',h.im.over q'⟩

theorem Twins.scale (h : Twins z x) (q' : Lift q d) : Twins (times z q) (x.scale d) :=
  ⟨h.re.times q',h.im.times q'⟩

theorem Twins.product (h : Twins z x) (k : Twins w y) :
    Twins (value (_root_.ExpLUT.LDL.product z w)) (x.times y) :=
  ⟨(h.re.times k.re).minus (h.im.times k.im),(h.re.times k.im).plus (h.im.times k.re)⟩

theorem Twins.minus (h : Twins z x) (k : Twins w y) :
    Twins (value (component .minus z w)) (x.minus y) :=
  ⟨h.re.minus k.re,h.im.minus k.im⟩

theorem Twins.plus (h : Twins z x) (k : Twins w y) :
    Twins (value (component .plus z w)) (x.plus y) :=
  ⟨h.re.plus k.re,h.im.plus k.im⟩

theorem Twins.correct (h : Twins z x) (k : Twins w y) (l : Twins u v) :
    Twins (correction z w u) (x.minus (y.times v.star)) :=
  h.minus (k.product l.adj)

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
