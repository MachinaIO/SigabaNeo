import SigabaNeoStd.Lattices.GPU.Runtime.Operator
import SigabaNeoStd.Lattices.GPU.Runtime.ScalarGates
import SigabaNeoStd.Lattices.GPU.Runtime.ArithmeticLoop
import SigabaNeoStd.Lattices.GPU.Runtime.Scale
import SigabaNeoStd.Lattices.GPU.Runtime.ExpandSigned
import SigabaNeoStd.Lattices.GPU.Runtime.Dot

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Network NatWire

namespace Arithmetic

def operator (s : Shape) (o : Op) : Operator o.arity where
  name := match o with
    | .add => ⟨"MatrixAdd",by decide⟩
    | .sub => ⟨"MatrixSub",by decide⟩
    | .neg => ⟨"MatrixNeg",by decide⟩
  image := o.image
  apply x y := ⟨argument s o x y,result s o x y,0⟩
  gates x y := reply s.width s.count fun i ↦
    let q := s.q i
    let a := (load x s.width i).rem q
    let b := (load y s.width i).rem q
    match o with
    | .add => (a.add b).rem q
    | .sub => ((a.add (lit q)).sub b).rem q
    | .neg => ((lit q).sub a).rem q

theorem computes (s : Shape) (o : Op) : (operator s o).Computes := by
  intro C x y r
  apply Network.output_eq
  intro i _
  cases o <;> simp only [read_rem,read_add,read_sub,read_lit,read_load] <;> rfl

theorem kernel_correct (s : Shape) (o : Op) (x y : Words) (h : s.Valid)
    (fit : (argument s o x y).Fits) :
    (operator s o).kernel.Correct (operator s o).circuit .interleaved := by
  apply Operator.certify _ fit rfl (computes s o)
  · intro X Y; rfl
  · exact fun X Y => correct s o X Y h

end Arithmetic

namespace Scale

private def factorWire {C : Context} (v : Input) (x : Bus C) (k : ℕ) :=
  let q := v.s.modulus k
  if v.words = 0 then (load x 8 k).rem q else integer x 0 v.words q

def operator (v : Input) : Operator 2 where
  name := ⟨"MatrixScale",by decide⟩
  image := matrixScaleArt
  apply x y :=
    let u := {v with scalar := x, x := y}
    ⟨u.call,u.value,0⟩
  gates x y :=
    (ports 8 v.s.limbs (factorWire v x)).share (ports v.s.width v.s.count y) fun factors data ↦
      reply v.s.width v.s.count fun i ↦
        let q := v.s.q i
        let a := (lane 8 factors (v.s.limb i)).clip (q.log2+1)
        (((lane v.s.width data i).rem q).mul a).rem q

theorem computes (v : Input) (h : Valid v) : (operator v).Computes := by
  intro C x y r
  let u := {v with scalar := values x r, x := values y r}
  apply Word.share_eq
  intro D s a b ha hb
  apply Network.output_eq
  intro i hi
  have q := h.shape.q i
  have eq : (factorWire v x (v.s.limb i)).read r = u.factor i % v.s.q i := by
    simp only [factorWire,apply_ite (fun z : NatWire C ↦ z.read r),read_rem,read_load,
      read_integer x 0 v.words (v.s.modulus (v.s.limb i)) v.data.count,Input.factor,
      show u.words = v.words from rfl]
    split
    · rfl
    · rw [Nat.mod_eq_of_lt (Multiword.below u.data 0 v.words q.1)]
      rfl
  have lt := Nat.mod_lt (u.factor i) q.1
  rw [read_rem,read_mul,read_rem,read_lane,hb,ports_at _ _ _ hi,read_clip,read_lane,ha,
    ports_at _ _ _ (h.shape.limb i),eq,Nat.mod_eq_of_lt (lt.trans_le q.2),
    Nat.mod_eq_of_lt (lt.trans Nat.lt_log2_self),← Nat.mul_mod]
  rfl

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl (computes v h)
  · intro x y
    simp only [Operator.sizes,Prod.mk.injEq]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    funext i
    fin_cases i <;> rfl
  · intro x y hf
    exact correct {v with scalar := x, x := y}
      ⟨h.shape,h.words⟩ hf

end Scale

namespace ExpandSigned

def operator (v : Input) : Operator 1 where
  name := ⟨"ExpandSigned",by decide⟩
  image := expandSignedArt
  apply x _ :=
    let u := {v with x := x}
    ⟨u.call,u.value,0⟩
  gates x _ := reply v.s.width v.s.count fun i ↦
    signed (load x 8 (v.index i)) (v.s.q i)

theorem computes (v : Input) : (operator v).Computes := by
  intro C x y r
  apply Network.output_eq
  intro i _
  rw [read_signed,read_load]
  rfl

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl (computes v)
  · intro x y; rfl
  · intro x y hf
    exact correct {v with x := x}
      ⟨h.shape⟩ hf

end ExpandSigned

namespace Dot

private def total {C : Context} (v : Input) (x y : Bus C) (i : ℕ) : ℕ → NatWire C
  | 0 => lit 0
  | k+1 =>
    let a := load x v.s.width (v.left i k)
    let b := load y v.rhs.width (if v.scalar then k else v.right i k)
    ((total v x y i k).add (a.mul b)).rem (v.q i)

private theorem total_eq {C : Context} (v : Input) (x y : Bus C) (i k : ℕ) (r : C.Input) :
    (total v x y i k).read r = (Input.acc {v with x := values x r, y := values y r} i k) := by
  induction k with
  | zero => simp [total,Input.acc]
  | succ k ih =>
    rw [total,read_rem,read_add,read_mul,read_load,read_load,ih]
    simp only [Input.acc,Finset.sum_range_succ]
    cases h : v.scalar <;> simp only [Input.b,Input.rhs,h,ite_true,Bool.false_eq_true,ite_false,
      Input.q,Input.slot,Input.a,Buffer.get,Shape.atWord,Shape.matrix,Nat.mod_add_mod] <;> rfl

def operator (v : Input) : Operator 2 where
  name := ⟨"Dot",by decide⟩
  image := dotArt
  apply x y :=
    let u := {v with x := x, y := y}
    ⟨u.call,u.value,0⟩
  gates x y := reply v.s.width v.size fun i ↦
    total v x y i v.s.cols

theorem computes (v : Input) : (operator v).Computes := by
  intro C x y r
  apply Network.output_eq
  intro i _
  exact total_eq v x y i v.s.cols r

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl (computes v)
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

end SigabaNeo.Lattices.GPU.Runtime
