import SigabaNeoStd.Lattices.GPU.Runtime.Operator
import SigabaNeoStd.Lattices.GPU.Runtime.Monomial
import SigabaNeoStd.Lattices.GPU.Runtime.ScalarGates
import SigabaNeoStd.Lattices.GPU.Runtime.LanesCircuit
import SigabaNeoStd.Lattices.GPU.Runtime.PowerCircuit

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open NatWire Network

namespace Monomial

variable {C : Context}

private def index (v : Input) (x : Bus C) :=
  if v.words = 0 then signed (load x 8 0) v.s.period
  else integer x 0 v.words v.s.period

private theorem index_eq (v : Input) (x : Bus C) (r : C.Input) :
    (index v x).read r = Input.k {v with exponent := values x r} := by
  simp only [index,apply_ite (fun z : NatWire C ↦ z.read r),read_signed,read_load,
    read_integer x 0 v.words v.s.period (v.words+1)]
  rfl

private def result (v : Input) (k : NatWire C) (z : Bus C) (i : ℕ) :=
  let q := v.s.q i
  if v.eval then
    let e := ((lit (v.s.exponent i)).mul k).rem v.s.period
    ((variablePower (v.root i) q e).mul (z i)).rem q
  else
    let src := (((lit v.s.period).sub k).add (lit (v.s.j i))).rem v.s.period
    let a := gather v.s.degree (8*v.s.width) (src.rem v.s.degree)
      (fun j ↦ z (v.s.position i j))
    src.share (a.rem q) fun j b ↦ mux (j.lt (lit v.s.degree)) b (((lit q).sub b).rem q)

private theorem result_eq (v : Input) (h : Valid v) (k : NatWire C) (z : Bus C)
    (r : C.Input) (hk : k.read r = v.k)
    (hz : ∀ i < v.s.count, (z i).read r = v.s.atWord v.x i)
    (i : ℕ) (hi : i < v.s.count) : (result v k z i).read r = v.value i := by
  rw [result,Input.value]
  split
  · rw [read_rem,read_mul,variablePower_eq,read_rem,read_mul,read_lit,hk,hz i hi]
    rfl
  · apply read_share
    intro D s j b hj hb
    rw [read_rem,read_gather,read_rem,← hj,ite_eq_left (Nat.mod_lt _ h.shape.degree)] at hb
    rw [read_rem,read_add,read_sub,read_lit,read_lit,hk] at hj
    change j.read s = v.src i at hj
    rw [hj,← Input.position,hz _ (h.coeff hi)] at hb
    simp only [read_mux,test_lt,read_lit,read_rem,read_sub,hj,hb,decide_eq_true_eq,
      Shape.atWord,Shape.matrix,Buffer.get,Nat.mod_mod,Input.coeff,Input.position]

def operator (v : Input) : Operator 2 where
  name := ⟨"MultiplyMonomial",by decide⟩
  image := multiplyMonomialArt
  apply x y :=
    let u := {v with exponent := x, x := y}
    ⟨u.call,u.value,0⟩
  gates x y := feed v.s.width v.s.count (index v x) y fun k z ↦
    reply v.s.width v.s.count (result v k z)

theorem computes (v : Input) (h : Valid v) : (operator v).Computes := by
  intro C x y r
  let u := {v with exponent := values x r, x := values y r}
  apply feed_eq
  intro D s k z hk hz
  rw [index_eq] at hk
  apply Network.output_eq
  intro i hi
  exact result_eq u ⟨h.shape,h.words,h.radix⟩ k z s hk hz i hi

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl (computes v h)
  · intro x y
    simp only [Operator.sizes,Prod.mk.injEq]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    funext i
    fin_cases i <;> rfl
  · intro x y hf
    exact correct {v with exponent := x, x := y}
      ⟨h.shape,h.words,h.radix⟩ hf

end Monomial

end SigabaNeo.Lattices.GPU.Runtime
