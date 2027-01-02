import SigabaNeoStd.Lattices.GPU.Runtime.Operator
import SigabaNeoStd.Lattices.GPU.Runtime.Basis
import SigabaNeoStd.Lattices.GPU.Runtime.Concat
import SigabaNeoStd.Lattices.GPU.Runtime.Decompose
import SigabaNeoStd.Lattices.GPU.Runtime.Extract
import SigabaNeoStd.Lattices.GPU.Runtime.Integers
import SigabaNeoStd.Lattices.GPU.Runtime.Lift
import SigabaNeoStd.Lattices.GPU.Runtime.Pack
import SigabaNeoStd.Lattices.GPU.Runtime.Project
import SigabaNeoStd.Lattices.GPU.Runtime.Slice
import SigabaNeoStd.Lattices.GPU.Runtime.Transpose

/-! # Runtime conversion and layout circuits -/

namespace SigabaNeo.Lattices.GPU.Runtime

open SigabaNeo.Fixed SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

namespace Basis

def operator (v : Input) : Operator 1 where
  name := ⟨"Basis",by decide⟩
  image := basisArt
  apply x _ :=
    let u := {v with x := x}
    ⟨u.call,u.value,0⟩

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl
  · intro x y; rfl
  · intro x y hf
    exact correct {v with x := x}
      ⟨h.shape,h.mode,h.ordinary,h.length,h.range,h.sources,
        h.srcLimit,h.chunk,h.chunkLimit,h.index,h.limbs,h.width,h.target,h.retained,h.bound⟩ hf

end Basis

namespace Concat

def operator (v : Input) : Operator 2 where
  name := ⟨"Concat",by decide⟩
  image := concatArt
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
    fin_cases i <;> rfl
  · intro x y hf
    exact correct {v with x := x, y := y}
      ⟨h.shape,h.height,h.width,h.axis_lt,h.columns,h.rows,h.limit⟩ hf

end Concat

namespace Decompose

def operator (v : Input) : Operator 1 where
  name := ⟨"GadgetDecompose",by decide⟩
  image := gadgetDecomposeArt
  apply x _ :=
    let u := {v with x := x}
    ⟨u.call,u.value,0⟩

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl
  · intro x y
    simp only [Operator.sizes,Prod.mk.injEq]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    funext i
    fin_cases i; rfl
  · intro x y hf
    exact correct {v with x := x}
      ⟨h.shape,h.radix,h.digits,h.retained,h.keep,h.limbs,
        h.width,h.target,h.small,h.compact,h.limit,h.bound⟩ hf

end Decompose

namespace Extract

def operator (v : Input) : Operator 2 where
  name := ⟨"ExtractCoefficient",by decide⟩
  image := extractCoefficientArt
  apply x y :=
    let u := {v with index := x, x := y}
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
    exact correct {v with index := x, x := y}
      ⟨h.shape,h.count,h.limit⟩ hf

end Extract

namespace Integers

def operator (v : Input) : Operator v.arity where
  name := ⟨"Integers",by decide⟩
  image := integersArt
  apply x y :=
    let u := {v with x := x, indices := y}
    ⟨u.call,u.value,0⟩

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl
  · intro x y
    simp only [Operator.sizes,Prod.mk.injEq]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    funext i
    by_cases e : i.val = 0 <;> simp only [operator,Input.call,e,ite_true,ite_false] <;> rfl
  · intro x y hf
    exact correct {v with x := x, indices := y}
      ⟨h.shape,h.length,h.words,h.index,h.start,h.range,h.target,h.bound⟩ hf

end Integers

namespace Lift

def operator (v : Input) : Operator 1 where
  name := ⟨"LiftToConstPoly",by decide⟩
  image := liftToConstPolyArt
  apply x _ :=
    let u := {v with x := x}
    ⟨u.call,u.value,0⟩

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl
  · intro x y; rfl
  · intro x y hf
    exact correct {v with x := x}
      ⟨h.shape,h.extent⟩ hf

end Lift

namespace Pack

def operator (v : Input) : Operator 1 where
  name := ⟨"PackPolyCoeffs",by decide⟩
  image := packPolyCoeffsArt
  apply x _ :=
    let u := {v with x := x}
    ⟨u.call,u.value,0⟩

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl
  · intro x y; rfl
  · intro x y hf
    exact correct {v with x := x}
      ⟨h.shape,h.bits,h.total,h.single⟩ hf

end Pack

namespace Project

def operator (v : Input) : Operator 1 where
  name := ⟨"Project",by decide⟩
  image := projectArt
  apply x _ :=
    let u := {v with x := x}
    ⟨u.call,u.value,0⟩

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl
  · intro x y; rfl
  · intro x y hf
    exact correct {v with x := x}
      ⟨h.shape,h.count,h.selected,h.width,h.limit⟩ hf

end Project

namespace Slice

def operator (v : Input) : Operator 1 where
  name := ⟨"Slice",by decide⟩
  image := sliceArt
  apply x _ :=
    let u := {v with x := x}
    ⟨u.call,u.value,0⟩

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl
  · intro x y; rfl
  · intro x y hf
    exact correct {v with x := x}
      ⟨h.shape,h.height,h.width,h.length,h.rows,h.cols,h.coeffs⟩ hf

end Slice

namespace Transpose

def operator (v : Input) : Operator 1 where
  name := ⟨"Transpose",by decide⟩
  image := transposeArt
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

end Transpose

end SigabaNeo.Lattices.GPU.Runtime
