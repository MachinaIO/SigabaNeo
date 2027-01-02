import SigabaNeoStd.Lattices.NTT.Pairing
import SigabaNeoStd.Lattices.GPU.Runtime.Power
import SigabaNeoStd.Lattices.GPU.Runtime.BitReverse
import SigabaNeoStd.Lattices.GPU.Runtime.Correction
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeNtt
import SigabaNeoStd.Lattices.GPU.Runtime.Device

namespace SigabaNeo.Lattices.GPU.Runtime.Ntt
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3900000

/-! Radix-two negacyclic transforms. Each logical row is one polynomial
in one residue limb. Both directions use the roots from the parameter
array. The inverse receives reciprocal roots and a final scale per limb. -/
open SigabaNeo.Lattices.NTT
local notation "B" => (2^64 : ℕ)
abbrev code := ntt_kernel.body

structure Input where
  s : Shape
  inv : Bool
  roots : ℕ → ℕ
  scales : ℕ → ℕ
  x : ℕ → ℕ

structure Valid (v : Input) : Prop where
  shape : v.s.Valid
  power : 2^v.s.degree.log2 = v.s.degree

namespace Input
variable (v : Input)
abbrev n := v.s.degree
def rows := v.s.polys * v.s.limbs
def field (p : ℕ) := p%v.s.limbs
def q (p : ℕ) := v.s.modulus (v.field p)
def root (p : ℕ) := v.roots (v.field p)%B
def scale (p : ℕ) := v.scales (v.field p)%B
def index (p i : ℕ) := p*v.n+i
def args := [v.inv.toNat] ++ (List.ofFn fun i : Fin v.s.limbs => v.roots i%B) ++
  (List.ofFn fun i : Fin v.s.limbs => v.scales i%B)
def call : Invocation 1 where
  work := v.rows*256
  params := v.s.params v.args
  inputs := fun _ => v.s.matrix v.x
  width := v.s.width
  count := v.s.count

def m (j : ℕ) := if v.inv then v.n/(2*2^j) else 2^j
def gap (j : ℕ) := half v.n v.inv (2^j)
def pos (j i : ℕ) (side : Bool) := SigabaNeo.Lattices.NTT.position (v.gap j) i side
def exponent (j i : ℕ) := BitReverse.rev v.n (i/v.gap j+v.m j)
def twist (p j i : ℕ) := v.root p ^ v.exponent j i % v.q p
def source (p i : ℕ) := v.s.atWord v.x (v.index p i) % v.q p

def combine (p j i u y : ℕ) (side : Bool) :=
  let w := v.twist p j i
  let b := if v.inv then y else y*w%v.q p
  let d := (u+v.q p-b)%v.q p
  if side then (if v.inv then d*w%v.q p else d) else (b+u)%v.q p

def levels (v : Input) (p : ℕ) : ℕ → ℕ → ℕ
  | 0 => v.source p
  | j+1 => fun i =>
    let k := butterfly (v.gap j) i
    v.combine p j k (v.levels p j (v.pos j k false)) (v.levels p j (v.pos j k true)) (second (v.gap j) i)

def last (v : Input) (p : ℕ) := v.levels p v.n.log2
def result (p i : ℕ) := if v.inv then v.last p i*v.scale p%v.q p else v.last p i
def value (i : ℕ) := v.result (i/v.n) (i%v.n)

theorem count : v.s.count = v.rows*v.n := by
  unfold Shape.count Shape.stride rows n;ring

abbrev BlockId := Fin (v.call.grid.toNat * 1 * 1)
end Input

variable {v : Input} {i j k p : ℕ}

theorem Valid.pos (h : Valid v) : 0 < v.rows := Nat.mul_pos h.shape.polys h.shape.limbs
theorem Valid.work (h : Valid v) : 0 < v.call.work := Nat.mul_pos h.pos (by decide)
theorem Valid.rows (h : Valid v) : v.rows < 2^62 :=
  (Nat.le_mul_of_pos_right _ h.shape.degree).trans_lt (v.count.symm.trans_lt h.shape.bound)
theorem Valid.degree (h : Valid v) : v.n < 2^62 :=
  (Nat.le_mul_of_pos_left _ h.pos).trans_lt (v.count.symm.trans_lt h.shape.bound)
theorem Valid.n64 (h : Valid v) : v.n < B := h.shape.small.2.2.1
theorem Valid.width (h : Valid v) : 0 < v.s.width := by have := h.shape.width;omega
theorem Valid.field (h : Valid v) (p : ℕ) : v.field p < v.s.limbs := Nat.mod_lt _ h.shape.limbs
theorem Valid.q (h : Valid v) (p : ℕ) : 2 ≤ v.q p ∧ v.q p ≤ 2^(8*v.s.width) :=
  h.shape.moduli _ (h.field p)
theorem Valid.modulus (h : Valid v) (p : ℕ) : 0 < v.q p ∧ v.q p ≤ B :=
  ⟨lt_of_lt_of_le (by decide : 0 < 2) (h.q p).1,(h.q p).2.trans h.shape.limit⟩
theorem Valid.index (_h : Valid v) (hp : p < v.rows) (hi : i < v.n) :
    v.index p i < v.s.count := by rw [v.count];exact Coord.pack hp hi
theorem Valid.split (h : Valid v) (hj : j < v.n.log2) : Pairing v.n (v.gap j) :=
  Pairing.pow h.power.symm _ hj

theorem levels_at (h : Valid v) (hj : j < v.n.log2) (p i : ℕ) (side : Bool) :
    v.levels p (j+1) (v.pos j i side) =
      v.combine p j i (v.levels p j (v.pos j i false)) (v.levels p j (v.pos j i true)) side := by
  simp only [Input.levels,Input.pos,Pairing.owner (h.split hj).pos,Pairing.side (h.split hj).pos]

theorem levels_lt (h : Valid v) (p j i : ℕ) : v.levels p j i < v.q p := by
  cases j
  · exact Nat.mod_lt _ (h.modulus p).1
  · rw [Input.levels]
    unfold Input.combine
    dsimp only
    split
    · split <;> exact Nat.mod_lt _ (h.modulus p).1
    · exact Nat.mod_lt _ (h.modulus p).1

theorem result_lt (h : Valid v) (p i : ℕ) : v.result p i < 2^(8*v.s.width) := by
  apply Nat.lt_of_lt_of_le _ (h.q p).2
  rw [Input.result];split
  · exact Nat.mod_lt _ (h.modulus p).1
  · exact levels_lt h ..

theorem value_at (h : Valid v) (p : ℕ) (hi : i < v.n) :
    v.value (v.index p i) = v.result p i := by
  rw [Input.value,Input.index,Nat.mul_add_mod_of_lt hi,add_comm,Nat.add_mul_div_right _ _ h.shape.degree,
    Nat.div_eq_of_lt hi,zero_add]

end SigabaNeo.Lattices.GPU.Runtime.Ntt
