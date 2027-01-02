import SigabaNeoStd.Lattices.GPU.Runtime.Network
import SigabaNeoStd.Circuit.Unsigned.Bind

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

namespace Network
variable {C : Context} {n m w : ℕ}

def lane (w : ℕ) (z : Word C m) (i : ℕ) : NatWire C :=
  NatWire.ofWord (z.slice (8*w*i) (8*w))

theorem read_lane (w : ℕ) (z : Word C m) (i : ℕ) (r : C.Input) :
    (lane w z i).read r = (z.bits r).toNat / 2^(8*w*i) % 2^(8*w) := by
  rw [lane,NatWire.read_ofWord,Word.bits_slice,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]

theorem lane_ports (data : Bus C) (r : C.Input) (i : ℕ) (hi : i < n) :
    (lane w (ports w n data) i).read r = (data i).read r % 2^(8*w) := by
  rw [read_lane,ports_at _ _ _ hi]

/-- Fan a computed word and a bank of input lanes out to an entire kernel. -/
def feed (w n : ℕ) (k : NatWire C) (y : Bus C)
    (f : {D : Context} → NatWire D → Bus D → Word D m) :=
  k.wire.share (ports w n y) fun a z ↦ f (.ofWord a) (lane w z)

theorem feed_eq (k : NatWire C) (y : Bus C)
    (f : {D : Context} → NatWire D → Bus D → Word D m)
    (r : C.Input) (val : BitVec m)
    (step : ∀ {D : Context} (s : D.Input) (a : NatWire D) (z : Bus D),
      a.read s = k.read r → (∀ i < n, (z i).read s = values y r i % 2^(8*w)) →
      (f a z).bits s = val) :
    (feed w n k y f).bits r = val := by
  apply Word.share_eq
  intro D s a z ha hz
  apply step s
  · rw [NatWire.read_ofWord,ha]; rfl
  · intro i hi
    rw [read_lane,hz,ports_at _ _ _ hi]; rfl

end Network

end SigabaNeo.Lattices.GPU.Runtime
