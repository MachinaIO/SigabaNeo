import SigabaNeoStd.Lattices.GPU.Runtime.Operator
import SigabaNeoStd.Lattices.GPU.Runtime.RadixGates
import SigabaNeoStd.Lattices.GPU.Runtime.LanesCircuit
import SigabaNeoStd.Lattices.GPU.Runtime.Integers

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Network NatWire

namespace Integers

variable {C : Context}

private def position (v : Input) (y : Bus C) (i : ℕ) : NatWire C :=
  if v.gather then load y 8 (i%v.length) else lit (i%v.length+v.start)

private theorem position_eq (v : Input) (y : Bus C) (r : C.Input) (i : ℕ) :
    (position v y i).read r = Input.pos {v with indices := values y r} i := by
  simp only [position,apply_ite (fun z : NatWire C ↦ z.read r),read_load,read_lit]
  rfl

private def source (v : Input) (x y : Bus C) (i : ℕ) : Bus C := fun j ↦
  let index := fun l ↦ (v.src (j+0)).index*v.s.degree+(v.poly i*v.s.stride+l)
  if v.gather then
    gather v.s.degree (8*v.s.width) (position v y i) fun l ↦ x (index l)
  else load x v.s.width (index (i%v.length+v.start))

private theorem sources (v : Input) (x y : Bus C) (r : C.Input) (i : ℕ)
    (ok : (position v y i).read r < v.s.degree) :
    Mixed.Sources (v.stream i) (Input.stream {v with x := values x r, indices := values y r} i)
      (source v x y i) r := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro j
  rw [source]
  split
  · rw [read_gather,ite_eq_left ok,position_eq]
    rfl
  · rename_i no
    rw [read_load]
    simp only [Input.stream,Mixed.series,Input.baseAt,Input.pos,ite_eq_right no,Shape.atWord,
      Shape.matrix,Buffer.get,Input.poly]

private def magnitude (v : Input) (x y : Bus C) (i : ℕ) :=
  let a := Mixed.accumulate (v.stream i) (source v x y i) v.s.limbs
  let z := Mixed.decode v.plaintext ((v.stream i).weight v.s.limbs) a
  let val := if v.decode then (if v.boolean then bit (z.eq (lit 0)).inv else z) else a
  mux ((position v y i).lt (lit v.s.degree)) val (lit 0)

private theorem magnitude_eq (v : Input) (x y : Bus C) (r : C.Input) (i : ℕ) :
    (magnitude v x y i).read r =
      Input.magnitude {v with x := values x r, indices := values y r} i := by
  let u := {v with x := values x r, indices := values y r}
  have pos : (position v y i).read r = u.pos i := position_eq ..
  simp only [magnitude,read_mux,test_lt,read_lit,decide_eq_true_eq]
  split
  · rename_i ok
    have h := sources v x y r i ok
    change _ = u.magnitude i
    rw [Input.magnitude,ite_eq_left (show u.pos i < u.s.degree by rw [← pos]; exact ok)]
    simp only [apply_ite (fun z : NatWire C ↦ z.read r),read_bit,Flag.test_inv,
      NatWire.test_eq,read_lit,h.read_decode,h.read_accumulate,← decide_not]
    rfl
  · rename_i no
    change 0 = u.magnitude i
    rw [Input.magnitude,ite_eq_right (show ¬u.pos i < u.s.degree by rw [← pos]; exact no)]

private def record (v : Input) (x y : Bus C) (i : ℕ) :=
  (magnitude v x y i).shl 64

private theorem record_at {n w : ℕ} (f : Bus C) (r : C.Input) (j : ℕ) (hj : j < n*w) :
    ((ports (8*w) n f).bits r).toNat / 2^(8*8*j) % 2^(8*8) =
      (f (j/w)).read r / 2^(64*(j%w)) % 2^64 := by
  have hw : 0 < w := Nat.pos_of_ne_zero (by intro h; simp [h] at hj)
  have h := Nat.mod_lt j hw
  have he := ports_at (w:=8*w) f r (j/w) (Coord.unpack hj hw)
  rw [← Nat.mul_assoc 8 8 w,show 8*8 = 64 by rfl,Nat.mul_assoc 64 w (j/w),
    show 64*w = 64*(j%w) + 64*(w-j%w) by rw [← Nat.mul_add,Nat.add_sub_of_le h.le],
    pow_add] at he
  have m := congrArg (fun z ↦ z / 2^(64*(j%w)) % 2^64) he
  rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : 64 ≤ 64*(w-j%w))),
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : 64 ≤ 64*(w-j%w))),
    Nat.div_div_eq_div_mul,← pow_add,← Nat.mul_add,Nat.div_add_mod] at m
  exact m

def operator (v : Input) : Operator v.arity where
  name := ⟨"Integers",by decide⟩
  image := integersArt
  apply x y :=
    let u := {v with x := x, indices := y}
    ⟨u.call,u.value,0⟩
  gates x y :=
    (ports (8*(v.words+1)) v.work (record v x y)).share (.constant 0 0) fun z _ ↦
      reply 8 v.count (lane 8 z)

theorem computes (v : Input) : (operator v).Computes := by
  intro C x y r
  let u := {v with x := values x r, indices := values y r}
  apply Word.share_eq
  intro D s z _ hz _
  apply Network.output_eq
  intro j hj
  rw [read_lane,hz,record_at (n:=v.work) (w:=v.words+1) _ _ j hj,record,read_shl,magnitude_eq]
  change u.magnitude (v.owner j) * 2^64 / 2^(64*v.field j) % 2^64 =
    if v.field j = 0 then 0 else Digits.digit (2^64) (u.magnitude (v.owner j)) (v.field j-1)
  cases v.field j with
  | zero => simp
  | succ k =>
    rw [Nat.mul_succ,pow_add,Nat.mul_div_mul_right _ _ (by decide : 0 < 2^64),
      ite_eq_right (by omega),Nat.add_sub_cancel,Digits.digit,pow_mul]

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl (computes v)
  · intro x y
    simp only [Operator.sizes,Prod.mk.injEq]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    funext i
    by_cases e : i.val = 0 <;> simp only [operator,Input.call,e,ite_true,ite_false] <;> rfl
  · intro x y hf
    exact correct {v with x := x, indices := y}
      ⟨h.shape,h.length,h.words,h.index,h.start,h.range,h.target,h.bound⟩ hf

end Integers

end SigabaNeo.Lattices.GPU.Runtime
