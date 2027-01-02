import SigabaNeoStd.Lattices.GPU.Runtime.Operator
import SigabaNeoStd.Lattices.GPU.Runtime.ScalarGates
import SigabaNeoStd.Lattices.GPU.Runtime.MatrixMul
import SigabaNeoStd.Crypto.DLog

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Network NatWire

namespace MatrixMul

variable {C : Context}

private def accumulateWire (p : ℕ) (negative : Bool) (a b : NatWire C) :=
  if negative then ((a.add (lit p)).sub b).rem p else (a.add b).rem p

private theorem acc_eq (p : ℕ) (neg : Bool) (a b : NatWire C) (r : C.Input) :
    (accumulateWire p neg a b).read r = accumulate p neg (a.read r) (b.read r) := by
  cases neg <;> simp [accumulateWire,accumulate]

private def inner (d : Dense) (v : Input) (x y : Bus C) (i k : ℕ) (a : NatWire C) :
    ℕ → NatWire C
  | 0 => a
  | j+1 =>
    let l := load x v.s.width (d.lhs v i k j)
    let raw := load y (if d.compact then 8 else v.s.width) (d.rhs v i k j)
    let b := if d.compact then signed raw (v.s.q i) else raw
    accumulateWire (v.s.q i) (decide (v.s.j i < j)) (inner d v x y i k a j)
      ((b.mul l).rem (v.s.q i))

private theorem inner_eq (d : Dense) (v : Input) (x y : Bus C) (i k : ℕ)
    (a : NatWire C) (j : ℕ) (r : C.Input) :
    (inner d v x y i k a j).read r =
      d.inner {v with x := values x r, y := values y r} i k (a.read r) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [inner,acc_eq,ih,read_rem,read_mul,Dense.inner]
    simp only [apply_ite (fun z : NatWire C ↦ z.read r),read_signed,read_load]
    rfl

private def dense (d : Dense) (v : Input) (x y : Bus C) (i : ℕ) : ℕ → NatWire C
  | 0 => lit 0
  | k+1 => inner d v x y i k (dense d v x y i k) (d.length v)

private theorem dense_eq (d : Dense) (v : Input) (x y : Bus C) (i k : ℕ) (r : C.Input) :
    (dense d v x y i k).read r = d.acc {v with x := values x r, y := values y r} i k := by
  induction k with
  | zero => exact read_lit ..
  | succ k ih => rw [dense,inner_eq,ih,Dense.acc]; rfl

private def strided (d : Strided) (v : Input) (x y : Bus C) (i : ℕ) : ℕ → NatWire C
  | 0 => lit 0
  | k+1 =>
    let l := load x v.s.width (d.leftBase v i+Strided.slot v i k)
    let b := load y 8 (d.rightBase v i+k)
    accumulateWire (v.s.q i) (Strided.negative v i k) (strided d v x y i k)
      ((b.mul l).rem (v.s.q i))

private theorem strided_eq (d : Strided) (v : Input) (x y : Bus C) (i k : ℕ) (r : C.Input) :
    (strided d v x y i k).read r = d.acc {v with x := values x r, y := values y r} i k := by
  induction k with
  | zero => exact read_lit ..
  | succ k ih =>
    rw [strided,acc_eq,ih,read_rem,read_mul,read_load,read_load,Strided.acc]
    rfl

private def gadget (d : Gadget) (v : Input) (x y : Bus C) (i : ℕ) :=
  let side := (load x 8 0).rem 2
  let msg := (load y 8 (Gadget.msgIndex v i)).rem 2
  let skip := (msg.eq (lit 1)).inv.or ((lit (Gadget.groupIndex v i%2)).eq side)
  let zero := (side.eq (lit 0)).and (.lit (decide (v.s.j i ≠ 0)))
  let hit := decide (Gadget.tower v i%v.s.limbs = v.s.limb i)
  let c := DLog.powMod (d.root v i) (Gadget.digit v i) (v.s.q i)
  mux (skip.or zero) (lit 0) (lit (if hit then c else 0))

private theorem gadget_eq (d : Gadget) (v : Input) (x y : Bus C) (i : ℕ) (r : C.Input) :
    (gadget d v x y i).read r =
      d.value {v with x := values x r, y := values y r} i := by
  let a := {v with x := values x r, y := values y r}
  simp only [gadget,read_mux,Flag.test_or,Flag.test_inv,Flag.test_and,Flag.test_lit,
    test_eq,read_rem,read_load,read_lit,DLog.powMod_eq,decide_not]
  change (if (d.skip a i || (decide (d.side a = 0) && decide (a.s.j i ≠ 0))) then 0 else
    if decide (Gadget.tower a i%a.s.limbs = a.s.limb i) then
      d.root a i ^ Gadget.digit a i % a.s.q i else 0) = d.value a i
  simp only [Gadget.value,Gadget.active,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  split_ifs <;> simp_all

def operator (v : Input) (f : Form) : Operator 2 where
  name := ⟨"MatrixMul",by decide⟩
  image := matrixMulArt
  apply x y :=
    let u := {v with x := x, y := y}
    ⟨u.call f,value u f,0⟩
  gates x y := reply v.s.width v.s.count fun i ↦
    match f with
    | .dense d => dense d v x y i v.terms
    | .strided d => strided d v x y i v.terms
    | .gadget d => gadget d v x y i

theorem computes (v : Input) (f : Form) : (operator v f).Computes := by
  intro C x y r
  apply Network.output_eq
  intro i _
  cases f with
  | dense d => exact dense_eq d v x y i v.terms r
  | strided d => exact strided_eq d v x y i v.terms r
  | gadget d => exact gadget_eq d v x y i r

theorem kernel_correct (v : Input) (f : Form) (h : Valid v f) (fit : (v.call f).Fits) :
    (operator v f).kernel.Correct (operator v f).circuit .interleaved := by
  apply Operator.certify _ fit rfl (computes v f)
  · intro x y
    simp only [Operator.sizes,Prod.mk.injEq]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    funext i
    cases f <;> fin_cases i <;> rfl
  · intro x y hf
    cases f <;> exact correct {v with x := x, y := y} _
      ⟨h.shape,h.terms,h.limitTerms,h.left,h.right,h.strides⟩ hf

end MatrixMul

end SigabaNeo.Lattices.GPU.Runtime
