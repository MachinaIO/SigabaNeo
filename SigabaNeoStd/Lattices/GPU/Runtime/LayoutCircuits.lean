import SigabaNeoStd.Lattices.GPU.Runtime.Operator
import SigabaNeoStd.Lattices.GPU.Runtime.ScalarGates
import SigabaNeoStd.Lattices.GPU.Runtime.Concat
import SigabaNeoStd.Lattices.GPU.Runtime.Project
import SigabaNeoStd.Lattices.GPU.Runtime.Slice
import SigabaNeoStd.Lattices.GPU.Runtime.Transpose
import SigabaNeoStd.Lattices.GPU.Runtime.Extract
import SigabaNeoStd.Lattices.GPU.Runtime.Pack
import SigabaNeoStd.Lattices.GPU.Runtime.Lift

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Network NatWire

namespace Concat

def operator (v : Input) : Operator 2 where
  name := ⟨"Concat",by decide⟩
  image := concatArt
  apply x y :=
    let u := {v with x := x, y := y}
    ⟨u.call,u.value,0⟩
  gates x y := reply v.s.width v.size fun i ↦
    if v.row i < v.s.rows ∧ v.col i < v.s.cols then load x v.s.width (v.src i)
    else if v.row i < v.rows-v.h ∨ v.col i < v.cols-v.w then lit 0
    else load y v.s.width (v.src' i)

theorem computes (v : Input) : (operator v).Computes := by
  intro C x y r
  apply Network.output_eq
  intro i _
  simp only [apply_ite (fun z : NatWire C ↦ z.read r),read_load,read_lit]
  rfl

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl (computes v)
  · intro x y
    simp only [Operator.sizes,Prod.mk.injEq]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    funext i
    fin_cases i <;> rfl
  · intro x y hf
    exact correct {v with x := x, y := y}
      ⟨h.shape,h.height,h.width,h.axis_lt,h.columns,h.rows,h.limit⟩ hf

end Concat

namespace Project

def operator (v : Input) : Operator 1 where
  name := ⟨"Project",by decide⟩
  image := projectArt
  apply x _ :=
    let u := {v with x := x}
    ⟨u.call,u.value,0⟩
  gates x _ := reply v.width v.size fun i ↦
    (load x v.s.width (v.src i)).rem (v.q i)

theorem computes (v : Input) : (operator v).Computes := by
  intro C x y r
  apply Network.output_eq
  intro i _
  rw [read_rem,read_load]
  rfl

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl (computes v)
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
  gates x _ := reply v.s.width v.size fun i ↦ load x v.s.width (v.src i)

theorem computes (v : Input) : (operator v).Computes := by
  intro C x y r
  apply Network.output_eq
  intro i _
  exact read_load ..

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl (computes v)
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
  gates x _ := reply v.s.width v.s.count fun k ↦
    let i := v.src k
    let a := load x v.s.width i
    let q := v.s.q i
    if v.adj ∧ !v.eval ∧ v.j i ≠ 0 then ((lit q).sub (a.rem q)).rem q else a

theorem computes (v : Input) : (operator v).Computes := by
  intro C x y r
  apply Network.output_eq
  intro i _
  simp only [apply_ite (fun z : NatWire C ↦ z.read r),read_rem,read_sub,read_lit,read_load]
  rfl

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl (computes v)
  · intro x y; rfl
  · intro x y hf
    exact correct {v with x := x}
      ⟨h.shape⟩ hf

end Transpose

namespace Extract

def operator (v : Input) : Operator 2 where
  name := ⟨"ExtractCoefficient",by decide⟩
  image := extractCoefficientArt
  apply x y :=
    let u := {v with index := x, x := y}
    ⟨u.call,u.value,0⟩
  gates x y := reply v.s.width v.size fun i ↦
    gather v.s.degree (8*v.s.width) (load x 8 (i%v.n)) fun k ↦ y (i/v.n*v.s.degree+k)

theorem computes (v : Input) : (operator v).Computes := by
  intro C x y r
  apply Network.output_eq
  intro i _
  rw [read_gather,read_load]
  rfl

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl (computes v)
  · intro x y
    simp only [Operator.sizes,Prod.mk.injEq]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    funext i
    fin_cases i <;> rfl
  · intro x y hf
    exact correct {v with index := x, x := y}
      ⟨h.shape,h.count,h.limit⟩ hf

end Extract

namespace Pack

def operator (v : Input) : Operator 1 where
  name := ⟨"PackPolyCoeffs",by decide⟩
  image := packPolyCoeffsArt
  apply x _ :=
    let u := {v with x := x}
    ⟨u.call,u.value,0⟩
  gates x _ := reply v.s.width v.s.count fun i ↦
    let bits := assemble 1 v.bits fun k ↦
      let j := v.start i+k
      if v.packed then (load x 1 (j/8)).shr (j%8) else load x 1 j
    let a := bits.rem (v.s.q i)
    let b := 2*v.s.limb i
    if v.encoded then mux (a.eq (lit 0)) (lit (v.repr b)) (lit (v.repr (b+1))) else a

theorem computes (v : Input) (h : Valid v) : (operator v).Computes := by
  intro C x y r
  apply Network.output_eq
  intro i _
  let u := {v with x := values x r}
  have he : Valid u := ⟨h.shape,h.bits,h.total,h.single⟩
  let a := assemble 1 v.bits fun k ↦
    let j := v.start i+k
    if v.packed then (load x 1 (j/8)).shr (j%8) else load x 1 j
  have eq : (a.rem (v.s.q i)).read r = u.payload i := by
    unfold a
    rw [read_rem,read_assemble]
    unfold Input.payload
    refine congrArg (· % v.s.q i) (Digits.pack_congr ?_)
    intro j _
    simp only [apply_ite (fun z : NatWire C ↦ z.read r),read_shr,read_load,Input.digit,
      Input.data,Buffer.get,u,values]
    split <;> rfl
  change (if v.encoded then mux ((a.rem (v.s.q i)).eq (lit 0))
    (lit (v.repr (2*v.s.limb i))) (lit (v.repr (2*v.s.limb i+1)))
    else a.rem (v.s.q i)).read r = u.value i
  rw [Input.value]
  change _ = if v.encoded then v.repr (2*v.s.limb i+u.payload i) else u.payload i
  split
  · rename_i enc
    have bound := payload_lt he enc i
    simp only [read_mux,test_eq,eq,read_lit,decide_eq_true_eq]
    split
    · rename_i hz; rw [hz,Nat.add_zero]
    · rw [show u.payload i = 1 by omega]
  · exact eq

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl (computes v h)
  · intro x y; rfl
  · intro x y hf
    exact correct {v with x := x}
      ⟨h.shape,h.bits,h.total,h.single⟩ hf

end Pack

namespace Lift

def operator (v : Input) : Operator 1 where
  name := ⟨"LiftToConstPoly",by decide⟩
  image := liftToConstPolyArt
  apply x _ :=
    let u := {v with x := x}
    ⟨u.call,u.value,0⟩
  gates x _ := reply v.s.width v.s.count fun i ↦
    if i%v.s.degree = 0 ∨ v.eval then
      let a := load x 8 (v.index i)
      if v.words = 0 then
        if v.asSigned then signed a (v.s.q i) else a.rem (v.s.q i)
      else integer x (v.start i) v.words (v.s.q i)
    else lit 0

theorem computes (v : Input) : (operator v).Computes := by
  intro C x y r
  apply Network.output_eq
  intro i _
  simp only [apply_ite (fun z : NatWire C ↦ z.read r),read_signed,read_rem,read_load,read_lit,
    read_integer x (v.start i) v.words (v.s.q i) v.data.count]
  rfl

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl (computes v)
  · intro x y; rfl
  · intro x y hf
    exact correct {v with x := x}
      ⟨h.shape,h.extent⟩ hf

end Lift

end SigabaNeo.Lattices.GPU.Runtime
