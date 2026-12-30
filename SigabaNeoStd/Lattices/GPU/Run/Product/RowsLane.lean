import SigabaNeoStd.Lattices.GPU.Run.Product.Common
import SigabaNeoStd.Lattices.GPU.Decode.RowDotProduct

namespace SigabaNeo.Lattices.GPU.Product
open PtxSym PtxSym.Grid SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


abbrev pairedCode := rowDotProduct_kernel.body
def pairedParams (d e : ℕ) := [u d,u e,u 8192]
def pairedSizes (d e : ℕ) : Fin 3 → ℕ := ![d*width e,2*d*width e,49168*e]

structure Lane where
  d : ℕ
  e : ℕ
  c : ℕ
  t : ℕ
  ins : Fin 3 → ByteArray
  inA : Fin 3 → UInt64
  outA : UInt64

namespace Lane
variable (L : Lane)
abbrev i := L.c*256+L.t
abbrev n := width L.e
abbrev digits := wordAt (L.ins 0)
abbrev weights := wordAt (L.ins 1)
abbrev q := wordAt (L.ins 2) (slot L.i)
abbrev r := wordAt (L.ins 2) (slot L.i+1)

structure Valid : Prop where
  range : Range L.e
  digit_pos : 0 < L.d
  digit_bound : L.d < 2^32
  lane : L.i < L.n
  addressable : 2*L.d*L.n < 2^60

/-- Accumulators for the two unrolled inner products. -/
def sum (base k : ℕ) := acc raw L.n L.digits L.weights L.q L.r L.i base k

/-- Registers needed to write the two results and the success code. -/
def outRegs : SymRegs :=
  [(0,u 256),(1,u L.c),(2,u L.t),(10,u L.e),(14,u 8192),(28,L.outA),
    (33,u (L.i%8192)),(34,u (L.i/8192))]

/-- Loop-invariant loads and index registers. -/
def fixed : SymRegs :=
  [(7,u L.d),(8,u L.d),(11,u L.e),(18,L.inA 0),(20,L.inA 1),(37,L.q),(38,L.r),
    (40,u (L.i%8192))] ++ L.outRegs

def startRegs : SymRegs :=
  (9,u L.d)::(41,u (L.d%2))::(42,if L.d = 1 then 1 else 0)::(43,0)::(44,0)::(45,0)::L.fixed

def loopRegs (k m : ℕ) : SymRegs :=
  (47,u k)::(46,u m)::(45,L.sum 0 k)::(44,L.sum L.d k)::L.fixed

def tailRegs (k : ℕ) : SymRegs :=
  (43,u k)::(45,L.sum 0 k)::(44,L.sum L.d k)::L.fixed

def doneRegs : SymRegs :=
  (45,L.sum 0 L.d)::(44,L.sum L.d L.d)::L.outRegs

end Lane

variable {Q : Prog Unit Nat Nat Loc Reg} {WL : Loc → Prop}
  {pA iD oD sA : UInt64} {s : TState Reg} {L : Lane} {k j m : ℕ}

theorem parity (j : ℕ) :
    low32 (u j &&& u 1) = u (j%2) := by
  rw [odd_ofNat j, low32_ofNat (by omega)]

theorem Lane.Valid.idx (h : L.Valid) : L.i < 2^32 := h.lane.trans h.range.bound

theorem Lane.Valid.slot_bound (h : L.Valid) : slot L.i+1 < 49168*L.e := by
  have hi : L.i < 8192*L.e := h.lane
  unfold slot
  omega

theorem Lane.sum_step (L : Lane) (base k : ℕ) : L.sum base (k+1) =
    Matrix.add L.q (mul L.q L.r (L.digits (k*L.n+L.i)) (L.weights ((base+k)*L.n+L.i)))
      (L.sum base k) := by rw [Lane.sum, acc]; rfl

theorem Lane.Valid.bounds (h : L.Valid) (hk : k < L.d) :
    k*L.n+L.i < L.d*L.n ∧ (L.d+k)*L.n+L.i < 2*L.d*L.n := by
  have h1 := Nat.mul_le_mul_right L.n (show k+1 ≤ L.d by omega)
  have h2 := Nat.mul_le_mul_right L.n (show L.d+k+1 ≤ 2*L.d by omega)
  rw [Nat.add_mul, one_mul] at h1 h2
  have := h.lane
  omega

theorem digit_offset (h : L.Valid) (hk : k < L.d) :
    shl64 ((u L.e * u k + u (L.i/8192)) * u 8192 + u (L.i%8192)) (u 3) =
      u (8*(k*L.n+L.i)) := by
  have h1 := (h.bounds hk).1
  have h2 := h.addressable
  have h3 := Nat.mul_le_mul_right L.n (show L.d ≤ 2*L.d by omega)
  rw [← UInt64.ofNat_mul, ← UInt64.ofNat_add, ← UInt64.ofNat_mul, ← UInt64.ofNat_add,
    show (L.e*k+L.i/8192)*8192+L.i%8192 = k*L.n+L.i by
      rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm (L.i/8192), Nat.div_add_mod]
      unfold Lane.n width; ring, shl64_ofNat (by omega)]

theorem key_offset (h : L.Valid) (hk : k < L.d) :
    shl64 (((u L.d+u k)*u L.e + u (L.i/8192))*u 8192 + u (L.i%8192)) (u 3) =
      u (8*((L.d+k)*L.n+L.i)) := by
  have h1 := (h.bounds hk).2
  have h2 := h.addressable
  rw [← UInt64.ofNat_add, ← UInt64.ofNat_mul, ← UInt64.ofNat_add, ← UInt64.ofNat_mul,
    ← UInt64.ofNat_add, show ((L.d+k)*L.e+L.i/8192)*8192+L.i%8192 = (L.d+k)*L.n+L.i by
      rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm (L.i/8192), Nat.div_add_mod]
      unfold Lane.n width; ring, shl64_ofNat (by omega)]

end SigabaNeo.Lattices.GPU.Product
