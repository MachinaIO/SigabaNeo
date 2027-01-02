import SigabaNeoStd.Lattices.GPU.Runtime.Operator
import SigabaNeoStd.Lattices.GPU.Runtime.ArithmeticLoop
import SigabaNeoStd.Lattices.GPU.Runtime.Automorphism
import SigabaNeoStd.Lattices.GPU.Runtime.Dot
import SigabaNeoStd.Lattices.GPU.Runtime.ExpandSigned
import SigabaNeoStd.Lattices.GPU.Runtime.MatrixMul
import SigabaNeoStd.Lattices.GPU.Runtime.Monomial
import SigabaNeoStd.Lattices.GPU.Runtime.Ntt
import SigabaNeoStd.Lattices.GPU.Runtime.Scale

/-! # Runtime arithmetic and matrix circuits -/

namespace SigabaNeo.Lattices.GPU.Runtime

open SigabaNeo.Fixed SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

namespace Arithmetic

def operator (s : Shape) (o : Op) : Operator o.arity where
  name := match o with
    | .add => ⟨"MatrixAdd",by decide⟩
    | .sub => ⟨"MatrixSub",by decide⟩
    | .neg => ⟨"MatrixNeg",by decide⟩
  image := o.image
  apply x y := ⟨argument s o x y,result s o x y,0⟩

theorem kernel_correct (s : Shape) (o : Op) (x y : Words) (h : s.Valid)
    (fit : (argument s o x y).Fits) :
    (operator s o).kernel.Correct (operator s o).circuit .interleaved := by
  apply Operator.certify _ fit rfl
  · intro X Y; rfl
  · exact fun X Y => correct s o X Y h

end Arithmetic

namespace Automorphism

def operator (v : Input) : Operator 2 where
  name := ⟨"RingAutomorphism",by decide⟩
  image := ringAutomorphismArt
  apply x y :=
    let u := {v with index := x 0, x := y}
    ⟨u.call,u.value,u.status⟩

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl
  · intro x y
    simp only [Operator.sizes,Prod.mk.injEq]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    funext i
    fin_cases i <;> rfl
  · intro x y hf
    exact correct {v with index := x 0, x := y}
      ⟨h.shape,h.radix⟩ hf

end Automorphism

namespace Dot

def operator (v : Input) : Operator 2 where
  name := ⟨"Dot",by decide⟩
  image := dotArt
  apply x y :=
    let u := {v with x := x, y := y}
    ⟨u.call,u.value,0⟩

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl
  · intro x y
    simp only [Operator.sizes,Prod.mk.injEq]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    funext i
    rcases v with ⟨s,scalar,u,w⟩
    cases scalar <;> fin_cases i <;> rfl
  · intro x y hf
    exact correct {v with x := x, y := y}
      ⟨h.shape⟩ hf

end Dot

namespace ExpandSigned

def operator (v : Input) : Operator 1 where
  name := ⟨"ExpandSigned",by decide⟩
  image := expandSignedArt
  apply x _ :=
    let u := {v with x := x}
    ⟨u.call,u.value,0⟩

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl
  · intro x y; rfl
  · intro x y hf
    exact correct {v with x := x}
      ⟨h.shape⟩ hf

end ExpandSigned

namespace MatrixMul

def operator (v : Input) (f : Form) : Operator 2 where
  name := ⟨"MatrixMul",by decide⟩
  image := matrixMulArt
  apply x y :=
    let u := {v with x := x, y := y}
    ⟨u.call f,value u f,0⟩

theorem kernel_correct (v : Input) (f : Form) (h : Valid v f) (fit : (v.call f).Fits) :
    (operator v f).kernel.Correct (operator v f).circuit .interleaved := by
  apply Operator.certify _ fit rfl
  · intro x y
    simp only [Operator.sizes,Prod.mk.injEq]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    funext i
    cases f <;> fin_cases i <;> rfl
  · intro x y hf
    cases f <;> exact correct {v with x := x, y := y} _
      ⟨h.shape,h.terms,h.limitTerms,h.left,h.right,h.strides⟩ hf

end MatrixMul

namespace Monomial

def operator (v : Input) : Operator 2 where
  name := ⟨"MultiplyMonomial",by decide⟩
  image := multiplyMonomialArt
  apply x y :=
    let u := {v with exponent := x, x := y}
    ⟨u.call,u.value,0⟩

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl
  · intro x y
    simp only [Operator.sizes,Prod.mk.injEq]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    funext i
    fin_cases i <;> rfl
  · intro x y hf
    exact correct {v with exponent := x, x := y}
      ⟨h.shape,h.words,h.radix⟩ hf

end Monomial

namespace Ntt

def operator (v : Input) : Operator 1 where
  name := ⟨"Ntt",by decide⟩
  image := nttArt
  apply x _ :=
    let u := {v with x := x}
    ⟨u.call,u.value,0⟩

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl
  · intro x y; rfl
  · intro x y hf
    exact correct {v with x := x}
      ⟨h.shape,h.power⟩ hf

end Ntt

namespace Scale

def operator (v : Input) : Operator 2 where
  name := ⟨"MatrixScale",by decide⟩
  image := matrixScaleArt
  apply x y :=
    let u := {v with scalar := x, x := y}
    ⟨u.call,u.value,0⟩

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl
  · intro x y
    simp only [Operator.sizes,Prod.mk.injEq]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    funext i
    fin_cases i <;> rfl
  · intro x y hf
    exact correct {v with scalar := x, x := y}
      ⟨h.shape,h.words⟩ hf

end Scale

end SigabaNeo.Lattices.GPU.Runtime
