import SigabaNeoStd.Lattices.GPU.Runtime.Network
import SigabaNeoStd.Circuit.Unsigned.Bind

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

namespace Network
variable {C : Context} {n m w : ℕ}

/-- A public row and column select pins directly from the shared bank.
Do not build a copy of an entire row for each output field. -/
def cell (w m : ℕ) (a : Word C n) (i j : ℕ) := a.slice (w*m*i+w*j) w

theorem cell_eq {D : Context} {x : Word D (w*m*n)} {s : D.Input}
    (f : ℕ → Word C (w*m)) (r : C.Input) (hx : x.bits s = (Word.collectBlocks f n).bits r)
    {i j : ℕ} (hi : i < n) (hj : j < m) :
    (cell w m x i j).bits s = blockAt w ((f i).bits r) j := by
  rw [cell,Word.bits_slice,hx,← Word.blockAt_collect f r i hi]
  apply BitVec.eq_of_getLsbD_eq
  intro l hl
  have lt : w*j + l < w*m :=
    (Nat.add_lt_add_left hl _).trans_le (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj)
  simp only [blockAt,BitVec.getLsbD_extractLsb',decide_eq_true hl,Bool.true_and,
    decide_eq_true lt,Nat.add_assoc]

def lane (w : ℕ) (z : Word C m) (i : ℕ) : NatWire C :=
  NatWire.ofWord (z.slice (8*w*i) (8*w))

theorem read_lane (w : ℕ) (z : Word C m) (i : ℕ) (r : C.Input) :
    (lane w z i).read r = (z.bits r).toNat / 2^(8*w*i) % 2^(8*w) := by
  rw [lane,NatWire.read_ofWord,Word.bits_slice,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]

theorem lane_ports (data : Bus C) (r : C.Input) (i : ℕ) (hi : i < n) :
    (lane w (ports w n data) i).read r = (data i).read r % 2^(8*w) := by
  rw [read_lane,ports_at _ _ _ hi]

/-- A full product only needs the largest possible residue on either side.
If the input already fits, the product's own reduction suffices. -/
def residueBits (q : ℕ) := (q-1).log2+1

theorem fitsResidue {a q : ℕ} (h : a < q) : a < 2^residueBits q :=
  (show a ≤ q-1 by omega).trans_lt Nat.lt_log2_self

def narrowFactor (q : ℕ) (a : NatWire C) :=
  if a.width ≤ residueBits q then a else a.rem q

theorem narrow_mod (q : ℕ) (a : NatWire C) (r : C.Input) :
    (narrowFactor q a).read r % q = a.read r % q := by
  unfold narrowFactor
  split
  · rfl
  · rw [NatWire.read_rem,Nat.mod_mod]

theorem narrow_lt {q : ℕ} (hq : 0 < q) (a : NatWire C) (r : C.Input) :
    (narrowFactor q a).read r < 2^residueBits q := by
  unfold narrowFactor
  split
  · exact (a.bound r).trans_le (Nat.pow_le_pow_right (by decide) ‹_›)
  · rw [NatWire.read_rem]
    exact fitsResidue (Nat.mod_lt _ hq)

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
