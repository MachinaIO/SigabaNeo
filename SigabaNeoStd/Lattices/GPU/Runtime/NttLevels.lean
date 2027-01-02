import SigabaNeoStd.Lattices.GPU.Runtime.NttArgs

namespace SigabaNeo.Lattices.GPU.Runtime.Ntt
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3600000

open Regs Reduction DoubleWord BitOps SigabaNeo.Lattices.NTT
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {p j k m n a y : ℕ} {N : Mem} {s z : Thread}

/-! The inverse visits the same powers of two in descending order. -/
theorem Valid.factor (h : Valid v) (hj : j < v.n.log2) :
    v.n = 2*2^j*2^(v.n.log2-(j+1)) := by
  rw [← pow_succ',← pow_add,Nat.add_sub_of_le hj,h.power]

theorem Valid.pieces (h : Valid v) (hj : j < v.n.log2) :
    0 < v.m j ∧ v.n = 2*v.m j*v.gap j := by
  have e : v.n/(2*2^j) = 2^(v.n.log2-(j+1)) := by
    conv => lhs;rw [h.factor hj,Nat.mul_div_cancel_left _ (by positivity)]
  rw [Input.m,Input.gap,half,e]
  split
  · exact ⟨by positivity,(h.factor hj).trans (by ring)⟩
  · exact ⟨by positivity,h.factor hj⟩

theorem Input.next (v : Input) (j : ℕ) :
    v.m (j+1) = if v.inv then v.m j/2 else 2*v.m j := by
  rw [Input.m,Input.m]
  split
  · rw [Nat.div_div_eq_div_mul,pow_succ,mul_assoc]
  · rw [pow_succ']

theorem Valid.doubled (h : Valid v) (hj : j < v.n.log2) : 2*v.m j ≤ v.n :=
  (Nat.le_mul_of_pos_right _ (h.split hj).pos).trans_eq (h.pieces hj).2.symm

theorem Valid.active (h : Valid v) (hj : j ≤ v.n.log2) :
    (v.m j ≠ 0 ∧ v.m j < v.n) ↔ j < v.n.log2 := by
  rcases hj.eq_or_lt with e|lt
  · rw [e,Input.m,h.power]
    have n : 0 < v.n := h.shape.degree
    split
    · rw [Nat.div_eq_of_lt (by omega : v.n < 2*v.n)];simp
    · simp
  · have := (h.pieces lt).1
    have := h.doubled lt
    omega

theorem Valid.m_lt (h : Valid v) (hj : j ≤ v.n.log2) : v.m j < B := by
  rcases hj.eq_or_lt with e|lt
  · rw [e,Input.m,h.power];split
    · exact (Nat.div_le_self ..).trans_lt h.n64
    · exact h.n64
  · exact ((h.active lt.le).mpr lt).2.trans h.n64

theorem Valid.divide (h : Valid v) (hj : j < v.n.log2) :
    v.n/(2*v.m j) = v.gap j := by
  obtain ⟨pos,e⟩ := h.pieces hj
  conv => lhs;left;rw [e]
  exact Nat.mul_div_cancel_left _ (by omega)

theorem Valid.pairs (h : Valid v) (hj : j < v.n.log2) : v.n/2 = v.m j*v.gap j := by
  conv => lhs;left;rw [(h.pieces hj).2,mul_assoc]
  exact Nat.mul_div_cancel_left _ (by decide)

theorem Valid.coord (h : Valid v) (hj : j < v.n.log2) (hi : i < v.n/2) :
    i/v.gap j+v.m j < v.n := by
  rw [h.pairs hj] at hi
  have := Coord.unpack hi (h.split hj).pos
  have := h.doubled hj
  omega

theorem Valid.pair (h : Valid v) (hj : j < v.n.log2) (hi : i < v.n/2) (side : Bool) :
    v.pos j i side < v.n := (h.split hj).inside hi side

theorem Valid.addresses (h : Valid v) (hp : p < v.rows) (hj : j < v.n.log2) (hi : i < v.n/2) :
    let left := plus (plus i (p*v.n)) (low (i/v.gap j) (v.gap j))
    left = v.index p (v.pos j i false) ∧
    plus left (v.gap j) = v.index p (v.pos j i true) := by
  have a := (h.index hp (h.pair hj hi false)).trans h.shape.bound
  have b := (h.index hp (h.pair hj hi true)).trans h.shape.bound
  have lo : v.pos j i false = i+i/v.gap j*v.gap j := by
    rw [Input.pos,Pairing.first,Nat.mul_comm (i/_)]
    have := Nat.div_add_mod i (v.gap j);omega
  have high : v.pos j i true = v.pos j i false+v.gap j := Pairing.next ..
  simp only [Input.index,high,lo,plus_eq,low_eq,base,Nat.mod_add_mod,Nat.add_mod_mod] at a b ⊢
  omega

end SigabaNeo.Lattices.GPU.Runtime.Ntt
