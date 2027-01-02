import SigabaNeoStd.Circuit.Unsigned.Fields
import SigabaNeoStd.Lattices.GPU.Runtime.Network
import SigabaNeoStd.Lattices.GPU.Runtime.MixedTable

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

/-! A mixed-radix accumulator. The only public data consulted from a series
are its moduli and factors. Source residues always enter on wires. -/
namespace Mixed
open Network NatWire
variable {C : Context}

def normalized (s : Series) (x : Bus C) (k : ℕ) :=
  (mulConst (s.factor k) (x k)).rem (s.q k)

def accumulate (s : Series) (x : Bus C) : ℕ → NatWire C
  | 0 => lit 0
  | k+1 => (accumulate s x k).share (normalized s x k) fun a b ↦
    let q := s.q k
    let diff := ((b.add (lit q)).sub (a.rem q)).rem q
    let digit := (mulConst (s.inv k) diff).rem q
    a.add (mulConst (s.weight k) digit)

def decode (t weight : ℕ) (a : NatWire C) : NatWire C :=
  let y := mulConst t a
  (ofWord (divRem weight y.wire)).share (lit 0) fun z _ ↦
    let qr := z.low (y.width+y.width)
    let q := ofWord (Word.upper y.width y.width qr)
    let m := ofWord (Word.lower y.width y.width qr)
    let half := ((m.shl 1).lt (lit weight)).inv
    (q.add (bit half)).rem t

theorem decode_eq (t weight : ℕ) (a : NatWire C) (r : C.Input) :
    (decode t weight a).read r =
      (t*a.read r/weight + (decide (weight ≤ 2*(t*a.read r%weight))).toNat)%t := by
  apply read_share
  intro D s z _ he _
  let y := mulConst t a
  have eq : ((z.low (y.width+y.width)).bits s) = (divRem weight y.wire).bits r := by
    rw [bits_low,he,read_ofWord,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [divRem_eq] at eq
  obtain ⟨q,m⟩ := Word.split_bits eq
  have lt := (mulConst t a).bound r
  rw [read_rem,read_add,Word.scalar q ((Nat.div_le_self ..).trans_lt lt),read_bit,
    Flag.test_inv,test_lt,read_shl,Word.scalar m ((Nat.mod_le ..).trans_lt lt),
    read_lit,pow_one,Nat.mul_comm _ 2]
  simp only [← decide_not,not_lt]
  change ((mulConst t a).read r/weight +
    (decide (weight ≤ 2*((mulConst t a).read r%weight))).toNat)%t = _
  rw [read_mulConst]

variable {s t : Series} {x : Bus C} {r : C.Input}

structure Sources (s t : Series) (x : Bus C) (r : C.Input) : Prop where
  modulus : s.q = t.q
  factor : s.factor = t.factor
  inverse : s.inv = t.inv
  raw : ∀ k, (x k).read r = t.raw k

namespace Sources

theorem weight (h : Sources s t x r) (n : ℕ) : s.weight n = t.weight n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Series.weight,ih,h.modulus,Series.weight]

theorem scaled (h : Sources s t x r) (k : ℕ) :
    (normalized s x k).read r = t.normalized k := by
  rw [normalized,read_rem,read_mulConst,h.modulus,h.factor,h.raw]
  rfl

theorem read_accumulate (h : Sources s t x r) (n : ℕ) :
    (accumulate s x n).read r = t.value n := by
  induction n with
  | zero => exact read_lit ..
  | succ n ih =>
    rw [accumulate]
    apply read_share
    intro D z a b ha hb
    simp only [read_add,read_mulConst,read_lit,read_rem,read_sub,ha,hb,ih,h.scaled,h.weight,
      h.modulus,h.inverse]
    rfl

theorem read_decode (h : Sources s t x r) (n p : ℕ) :
    (decode p (s.weight n) (accumulate s x n)).read r = t.rounded p n := by
  rw [decode_eq,h.read_accumulate,h.weight]
  rfl

end Sources
end Mixed

end SigabaNeo.Lattices.GPU.Runtime
