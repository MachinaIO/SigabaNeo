import SigabaNeoStd.Lattices.GPU.Runtime.Operator
import SigabaNeoStd.Lattices.GPU.Runtime.Monomial
import SigabaNeoStd.Lattices.GPU.Runtime.ScalarGates
import SigabaNeoStd.Lattices.GPU.Runtime.LanesCircuit
import SigabaNeoStd.Lattices.GPU.Runtime.PowerCircuit
import SigabaNeoStd.Circuit.Unsigned.Barrel
import SigabaNeoStd.Circuit.Unsigned.Fields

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

/-- A single twist per CRT limb and slot feeds all polynomials. -/
private def twist (v : Input) (k : NatWire C) (i : ℕ) :=
  let q := v.s.q i
  let e := (mulConst (v.s.exponent i) k).rem v.s.period
  variablePower (v.root i % q) q e

private theorem twist_eq (v : Input) (k : NatWire C) (i : ℕ) (r : C.Input) (hk : k.read r = v.k) :
    (twist v k (i%v.s.stride)).read r = v.root i ^ v.e i % v.s.q i := by
  have hj : v.s.j (i%v.s.stride) = v.s.j i := Nat.mod_mod_of_dvd _ (dvd_mul_right ..)
  have hl : v.s.limb (i%v.s.stride) = v.s.limb i := by
    unfold Shape.limb
    rw [Shape.stride,Nat.mod_mul_right_div_self,Nat.mod_mod]
  rw [twist,variablePower_eq,read_rem,read_mulConst,hk,← Nat.pow_mod]
  simp only [Shape.exponent,hj,Input.root,Shape.q,hl,Input.e]

private abbrev Data (v : Input) (C : Context) := Word C (8*(v.s.width*v.s.count))

private def evaluation (v : Input) (k : NatWire C) (z : Data v C) :=
  (ports 8 v.s.stride (twist v k)).share z fun bank a ↦
    reply v.s.width v.s.count fun i ↦
      let q := v.s.q i
      let t := (lane 8 bank (i%v.s.stride)).clip (residueBits q)
      (t.mul (narrowFactor q (lane v.s.width a i))).rem q

private theorem evaluation_eq (v : Input) (h : Valid v) (k : NatWire C) (z : Data v C)
    (r : C.Input) (hk : k.read r = v.k)
    (hz : ∀ i < v.s.count, (lane v.s.width z i).read r = v.s.atWord v.x i)
    (ev : v.eval = true) :
    (evaluation v k z).bits r =
      ReplyCodec.join (v.s.width*v.s.count) (.single 0 (v.call.output v.value).encode) := by
  apply Word.share_eq
  intro D d bank a hb ha
  apply Network.output_eq
  intro i hi
  have lim := Nat.mod_lt (v.root i ^ v.e i) (h.shape.q i).1
  have input : (lane v.s.width a i).read d = v.s.atWord v.x i := by
    rw [← hz i hi,read_lane,read_lane,ha]
  rw [read_rem,read_mul,read_clip,read_lane,hb,ports_at _ _ _ (Nat.mod_lt i h.shape.stride),
    twist_eq v k i r hk,Nat.mod_eq_of_lt (lim.trans_le (h.shape.q i).2),
    Nat.mod_eq_of_lt (fitsResidue lim),Nat.mul_mod,narrow_mod,input,← Nat.mul_mod,Input.value,
    ite_eq_left ev]

/-- The window starts at 2N-1-k. Numbering its input slots from one
keeps every offset below 2N. Each field carries a coefficient and its
negacyclic sign. -/
private def slot (v : Input) (z : Data v C) (p j : ℕ) :=
  let j := j+1
  let a := lane v.s.width z (p*v.s.degree+j%v.s.degree)
  (Word.constant 1 (decide (j%v.s.period < v.s.degree)).toNat).cat (a.low (8*v.s.width))

private def shifted (v : Input) (delta : NatWire C) (z : Data v C) (p : ℕ) :=
  window v.s.degree (v.s.period-1) delta (slot v z p)

private def coefficients (v : Input) (k : NatWire C) (z : Data v C) :=
  ((lit (v.s.period-1)).sub k).wire.share z fun d a ↦
    (Word.collectBlocks (shifted v (ofWord d) a) (v.s.polys*v.s.limbs)).share (.constant 0 0)
      fun ys _ ↦ reply v.s.width v.s.count fun i ↦
        let w := 8*v.s.width
        let q := v.s.q i
        let b := cell (1+w) v.s.degree ys (i/v.s.degree) (v.s.j i)
        applySign (Word.upper 1 w b).asFlag ((ofWord (Word.lower 1 w b)).rem q) q

private theorem coefficients_eq (v : Input) (h : Valid v) (k : NatWire C) (z : Data v C)
    (r : C.Input) (hk : k.read r = v.k)
    (hz : ∀ i < v.s.count, (lane v.s.width z i).read r = v.s.atWord v.x i)
    (ev : ¬v.eval = true) :
    (coefficients v k z).bits r =
      ReplyCodec.join (v.s.width*v.s.count) (.single 0 (v.call.output v.value).encode) := by
  apply Word.share_eq
  intro D s d a hd ha
  have delta : (ofWord d).read s = v.s.period-1-v.k := by
    rw [read_ofWord,hd]
    change ((lit (v.s.period-1)).sub k).read r = _
    rw [read_sub,read_lit,hk]
  apply Word.share_eq
  intro E t ys _ hy _
  apply Network.output_eq
  intro i hi
  have hp : i/v.s.degree < v.s.polys*v.s.limbs := by
    apply Coord.unpack _ h.shape.degree
    rwa [Shape.count,Shape.stride,Nat.mul_comm v.s.degree,← Nat.mul_assoc] at hi
  have e := cell_eq (shifted v (ofWord d) a) s hy hp (h.shape.j i)
  have off : v.s.period-1-v.k+v.s.j i+1 = v.s.period-v.k+v.s.j i := by have := h.k; omega
  rw [shifted,window_at _ _ (show (ofWord d).read s ≤ v.s.period-1 by omega) (h.shape.j i),
    delta,slot,off,Word.bits_cat,Word.bits_constant,bits_low] at e
  have addr : i/v.s.degree*v.s.degree+(v.s.period-v.k+v.s.j i)%v.s.degree = v.position i := by
    rw [Input.position,Shape.position_eq,Input.src,
      Nat.mod_mod_of_dvd _ (show v.s.degree ∣ v.s.period from dvd_mul_left ..)]
  rw [addr] at e
  have source : (lane v.s.width a (v.position i)).read s = v.s.atWord v.x (v.position i) := by
    rw [← hz _ (h.coeff hi),read_lane,read_lane,ha]
  rw [source] at e
  obtain ⟨flag,word⟩ := Word.split_bits e
  have bound : v.s.atWord v.x (v.position i) < 2^(8*v.s.width) :=
    (v.s.matrix v.x).fits _
  rw [read_applySign,Word.asFlag_eq flag,read_rem,Word.scalar word bound,
    Input.value,ite_eq_right ev]
  simp only [decide_eq_true_eq,Input.coeff,Input.src]
  rfl

def operator (v : Input) : Operator 2 where
  name := ⟨"MultiplyMonomial",by decide⟩
  image := multiplyMonomialArt
  apply x y :=
    let u := {v with exponent := x, x := y}
    ⟨u.call,u.value,0⟩
  gates x y :=
    (index v x).wire.share (ports v.s.width v.s.count y) fun k z ↦
      if v.eval then evaluation v (ofWord k) z else coefficients v (ofWord k) z

theorem computes (v : Input) (h : Valid v) : (operator v).Computes := by
  intro C x y r
  let u := {v with exponent := values x r, x := values y r}
  have hu : Valid u := ⟨h.shape,h.words,h.radix⟩
  apply Word.share_eq
  intro D s k z hk hz
  have ke : (ofWord k).read s = u.k := by
    rw [read_ofWord,hk]
    exact index_eq v x r
  have ze (i : ℕ) (hi : i < v.s.count) : (lane v.s.width z i).read s = v.s.atWord u.x i := by
    rw [read_lane,hz,ports_at _ _ _ hi]
    rfl
  by_cases yes : v.eval = true
  · erw [ite_eq_left yes]
    exact evaluation_eq u hu (ofWord k) z s ke ze yes
  · erw [ite_eq_right yes]
    exact coefficients_eq u hu (ofWord k) z s ke ze yes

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
