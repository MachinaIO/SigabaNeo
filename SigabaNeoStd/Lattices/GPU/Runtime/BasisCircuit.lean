import SigabaNeoStd.Lattices.GPU.Runtime.Operator
import SigabaNeoStd.Lattices.GPU.Runtime.RadixGates
import SigabaNeoStd.Lattices.GPU.Runtime.Basis

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Network NatWire

namespace Basis

variable {C : Context}

private def source (v : Input) (x : Bus C) (i : ℕ) : Bus C := fun j ↦
  load x v.s.width ((v.src (j+v.first i)).index*v.s.degree+v.baseAt i)

private theorem sources (v : Input) (x : Bus C) (r : C.Input) (i : ℕ) :
    Mixed.Sources (v.stream i) (Input.stream {v with x := values x r} i) (source v x i) r :=
  ⟨rfl,rfl,rfl,fun _ ↦ read_load ..⟩

private def weighted (v : Input) (x : Bus C) (i k : ℕ) : ℕ → NatWire C
  | 0 => lit 0
  | j+1 =>
    let y := Mixed.normalized (v.stream i) (source v x i) j
    (weighted v x i k j).share y fun a b ↦
      let neg := (lit (v.q i j)).lt ((lit 2).mul b)
      let mag := mux neg ((lit (v.q i j)).sub b) b
      let term := (mag.mul (lit (v.weight i k j))).rem (v.p k)
      mux neg (((a.add (lit (v.p k))).sub term).rem (v.p k)) ((term.add a).rem (v.p k))

private theorem weighted_eq (v : Input) (x : Bus C) (r : C.Input) (i k j : ℕ) :
    (weighted v x i k j).read r = Input.sum {v with x := values x r} i k j := by
  induction j with
  | zero => exact read_lit ..
  | succ j ih =>
    rw [weighted]
    apply read_share
    intro D s a b ha hb
    rw [(sources v x r i).scaled] at hb
    simp only [read_mux,test_lt,read_lit,read_mul,read_rem,read_add,read_sub,ha,hb,ih]
    rfl

private def evaluate (v : Input) (x : Bus C) (i k : ℕ) : NatWire C :=
  if v.weighted then weighted v x i k (v.size i)
  else
    let s := v.stream i
    let w := s.weight (v.size i)
    (Mixed.accumulate s (source v x i) (v.size i)).share (lit 0) fun a _ ↦
      let neg := (((lit 2).mul a).lt (lit w)).inv
      let seed := mux ((Flag.lit (decide (v.mode ≠ 0))).and neg) (lit (v.p k-1)) (lit 0)
      (a.add ((lit w).mul seed)).rem (v.p k)

private theorem evaluate_eq (v : Input) (x : Bus C) (r : C.Input) (i k : ℕ) :
    (evaluate v x i k).read r = Input.evaluation {v with x := values x r} i k := by
  let u := {v with x := values x r}
  change _ = if v.weighted then u.sum i k (v.size i) else u.exactValue i k
  rw [evaluate]
  split
  · exact weighted_eq ..
  · apply read_share
    intro D s a _ ha _
    have h := sources v x r i
    simp only [read_rem,read_add,read_mul,read_mux,read_lit,Flag.test_and,Flag.test_lit,
      Flag.test_inv,test_lt,ha,h.read_accumulate,h.weight,← decide_not,not_lt]
    rfl

private def resultWire (v : Input) (x : Bus C) (i k : ℕ) :=
  let p := v.p k
  if v.mode = 3 then
    let s := v.stream i
    let z := Mixed.decode p (s.weight (v.size i)) (Mixed.accumulate s (source v x i) (v.size i))
    if v.boolean then bit (z.eq (lit 0)).inv else z
  else
    let product := ((lit ((v.target k).scale%2^64)).mul (evaluate v x i k)).rem p
    if v.mode = 2 then
      let a := load x v.s.width ((v.target k).index*v.s.degree+v.baseAt i)
      let diff := (((a.rem p).add (lit p)).sub product).rem p
      ((lit ((v.target k).correction%2^64)).mul diff).rem p
    else product

private theorem resultWire_eq (v : Input) (x : Bus C) (r : C.Input) (i k : ℕ) :
    (resultWire v x i k).read r = Input.result {v with x := values x r} i k := by
  have h := sources v x r i
  simp only [resultWire,apply_ite (fun z : NatWire C ↦ z.read r),read_bit,Flag.test_inv,
    NatWire.test_eq,read_lit,read_rem,read_mul,read_sub,read_add,read_load,h.read_decode,
    evaluate_eq,← decide_not]
  rfl

def operator (v : Input) : Operator 1 where
  name := ⟨"Basis",by decide⟩
  image := basisArt
  apply x _ :=
    let u := {v with x := x}
    ⟨u.call,u.value,0⟩
  gates x _ := reply v.width v.count fun j ↦
    resultWire v x (v.owner j) (v.col j)

theorem computes (v : Input) : (operator v).Computes := by
  intro C x y r
  apply Network.output_eq
  intro j _
  exact resultWire_eq v x r _ _

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl (computes v)
  · intro x y; rfl
  · intro x y hf
    exact correct {v with x := x}
      ⟨h.shape,h.mode,h.ordinary,h.length,h.range,h.sources,
        h.srcLimit,h.chunk,h.chunkLimit,h.index,h.limbs,h.width,h.target,h.retained,h.bound⟩ hf

end Basis

end SigabaNeo.Lattices.GPU.Runtime
