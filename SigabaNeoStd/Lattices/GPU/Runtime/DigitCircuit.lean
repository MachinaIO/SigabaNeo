import SigabaNeoStd.Lattices.GPU.Runtime.Operator
import SigabaNeoStd.Lattices.GPU.Runtime.Decompose

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Network NatWire

namespace Decompose

variable {C : Context}

private def rawWire (v : Input) (x : Bus C) (i : ℕ) :=
  (load x v.s.width (v.src i)).rem (v.q i)

private def signWire (v : Input) (x : Bus C) (i : ℕ) :=
  (Flag.lit v.balanced).and ((lit (v.q i/2)).lt (rawWire v x i))

private def seedWire (v : Input) (x : Bus C) (i : ℕ) :=
  let a := rawWire v x i
  let sign := signWire v x i
  let mag := mux sign ((lit (v.q i)).sub a) a
  let adj := mag.sub (bit sign)
  if v.shift = 0 then mag else (adj.shr v.shift).add ((adj.shr (v.shift-1)).rem 2)

private def upWire (v : Input) (a : NatWire C) :=
  let z := a.rem v.radix
  let b := (lit v.radix).sub z
  let odd := ((a.div v.radix).rem 2).eq (lit 1)
  ((Flag.lit v.balanced).and (z.eq (lit 0)).inv).and
    ((b.lt z).or (odd.and (z.eq b)))

private theorem upWire_eq (v : Input) (a : NatWire C) (r : C.Input) :
    (upWire v a).test r = v.up (a.read r) := by
  simp only [upWire,Flag.test_and,Flag.test_or,Flag.test_inv,Flag.test_lit,NatWire.test_eq,test_lt,
    read_sub,read_lit,read_rem,read_div,Input.up,ne_eq,decide_not]

/-- Each iteration consumes the preceding quotient exactly once. -/
private def remainingWire (v : Input) (x : Bus C) (i : ℕ) : ℕ → NatWire C
  | 0 => seedWire v x i
  | d+1 => (remainingWire v x i d).share (lit 0) fun z _ ↦
    ((z.div v.radix).add (bit (upWire v z))).clip 64

private theorem signWire_eq (v : Input) (x : Bus C) (r : C.Input) (i : ℕ) :
    (signWire v x i).test r = (Input.negative {v with x := values x r} i) := by
  rw [signWire,Flag.test_and,Flag.test_lit,test_lt,read_lit,rawWire,read_rem,read_load]
  rfl

private theorem remainingWire_eq (v : Input) (x : Bus C) (r : C.Input) (h : Valid v) (i d : ℕ) :
    (remainingWire v x i d).read r = (Input.remaining {v with x := values x r} i d) := by
  let u := {v with x := values x r}
  have hu : Valid u := ⟨h.shape,h.radix,h.digits,h.retained,h.keep,h.limbs,
    h.width,h.target,h.small,h.compact,h.limit,h.bound⟩
  induction d with
  | zero =>
    simp only [remainingWire,seedWire,apply_ite (fun z : NatWire C ↦ z.read r),read_mux,
      read_sub,read_bit,read_shr,read_add,read_rem,signWire_eq,rawWire,read_load,read_lit]
    rfl
  | succ d ih =>
    rw [remainingWire]
    apply read_share
    intro D s a _ ha _
    rw [read_clip,read_add,read_div,read_bit,upWire_eq,ha,ih]
    exact Nat.mod_eq_of_lt (hu.bounds i (d+1)).1

private def outputDigit (v : Input) (x : Bus C) (i d k : ℕ) :=
  (remainingWire v x i d).share (bit (signWire v x i)) fun z sign ↦
    let a := z.rem v.radix
    let flip := upWire v z
    let mag := (mux flip ((lit v.radix).sub a) a).rem (v.p k)
    let neg := (sign.eq (bit flip)).inv
    mux neg (((lit (v.p k)).sub mag).rem (v.p k)) mag

private theorem outputDigit_eq (v : Input) (x : Bus C) (r : C.Input) (h : Valid v) (i d k : ℕ) :
    (outputDigit v x i d k).read r = (Input.result {v with x := values x r} i d k) := by
  let u := {v with x := values x r}
  rw [outputDigit]
  apply read_share
  intro D s z sign hz hs
  have e : ∀ a b : Bool, (!decide (a.toNat = b.toNat)) = (a ^^ b) := by decide
  have he : (upWire v z).test s = u.flip i d := by
    rw [upWire_eq,hz,remainingWire_eq _ _ _ h]
    rfl
  have ht : sign.read s = (u.negative i).toNat := by
    rw [hs,read_bit,signWire_eq]
  simp only [read_mux,Flag.test_inv,NatWire.test_eq,ht,read_bit,he,e,read_rem,read_sub,read_lit,
    hz,remainingWire_eq _ _ _ h]
  rfl

def operator (v : Input) : Operator 1 where
  name := ⟨"GadgetDecompose",by decide⟩
  image := gadgetDecomposeArt
  apply x _ :=
    let u := {v with x := x}
    ⟨u.call,u.value,0⟩
  gates x _ := reply v.width v.count fun j ↦
    outputDigit v x (v.owner j) (v.digit j) (v.limb j)

theorem computes (v : Input) (h : Valid v) : (operator v).Computes := by
  intro C x y r
  apply Network.output_eq
  intro j _
  exact outputDigit_eq v x r h _ _ _

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl (computes v h)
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

end SigabaNeo.Lattices.GPU.Runtime
