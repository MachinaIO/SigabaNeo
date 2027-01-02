import SigabaNeoStd.Lattices.GPU.Runtime.Mod64
import SigabaNeoStd.Lattices.GPU.Runtime.Digits
import SigabaNeoStd.Lattices.GPU.Runtime.DecodePackPolyCoeffs

namespace SigabaNeo.Lattices.GPU.Runtime.Pack
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3900000

open Regs Reduction DoubleWord
local notation "B" => (2^64 : ℕ)
abbrev code := packPolyCoeffs_kernel.body

/-! Little-endian coefficient packing. Inputs can be densely packed or
one bit per byte. An optional pair of codewords is indexed per CRT limb. -/
open BitOps

structure Input where
  s : Shape
  bits : ℕ
  packed : Bool
  encoded : Bool
  codes : ℕ → ℕ
  x : ℕ → ℕ

namespace Input

def total (v : Input) := v.s.polys*v.s.degree*v.bits
def repr (v : Input) (k : ℕ) := v.codes k % v.s.modulus (k/2)
def args (v : Input) := [v.bits,v.packed.toNat,v.encoded.toNat] ++
  if v.encoded then List.ofFn fun j : Fin (2*v.s.limbs) => v.repr j else []
def data (v : Input) : Buffer :=
  ⟨1,if v.packed then (v.total+7)/8 else v.total,v.x⟩
def coeff (v : Input) (i : ℕ) := i/v.s.stride*v.s.degree+i%v.s.degree
def start (v : Input) (i : ℕ) := v.coeff i*v.bits
def digit (v : Input) (i k : ℕ) :=
  let j := v.start i+k
  if v.packed then v.data.get (j/8)/2^(j%8)%2 else v.data.get j%2
def payload (v : Input) (i : ℕ) := Digits.pack 2 v.bits (v.digit i) % v.s.q i
def value (v : Input) (i : ℕ) :=
  if v.encoded then v.repr (2*v.s.limb i+v.payload i) else v.payload i

def call (v : Input) : Invocation 1 :=
  ⟨v.s.count,v.s.params v.args,fun _ => v.data,v.s.width,v.s.count,.empty,0⟩

def regs (v : Input) (L : PtxHeapLayout 1 1) (i : ℕ) : Bindings :=
  [(23,i),(27,v.s.count),(34,v.call.step),(12,v.s.stride),(7,L.paramsAddr),
   (8,inverse v.s.degree),(9,inverse v.s.limbs),(10,v.s.limbs),(11,v.s.degree),
   (16,v.bits),(29,v.encoded.toNat),(30,v.s.width),(31,plus (low v.s.limbs 3) 12),
   (35,L.outViewsDescAddr),(37,inverse v.s.stride),(38,v.packed.toNat),
   (39,neg64 v.s.degree),(40,L.inViewsDescAddr)]

def cycle (v : Input) (L : PtxHeapLayout 1 1) : Cycle :=
  ⟨39,183,147,130,v.regs L⟩

end Input

variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i : ℕ}

structure Valid (v : Input) : Prop where
  shape : v.s.Valid
  bits : 0 < v.bits
  total : v.total < B
  single : v.encoded = true → v.bits = 1

theorem Valid.pos (h : Valid v) : 0 < v.s.count := h.shape.count
theorem Valid.limit (h : Valid v) : v.s.count < 2^62 := h.shape.bound
theorem size_eq (h : Valid v) : low (low v.s.cols v.s.rows) (low v.s.degree v.s.limbs) =
    v.call.work := Regs.product h.shape

variable {k b x : ℕ}

theorem Valid.small (h : Valid v) : v.bits < B :=
  (Nat.le_mul_of_pos_left _ (Nat.mul_pos h.shape.polys h.shape.degree)).trans_lt h.total

theorem Valid.lt (h : Valid v) (i : ℕ) : 2 ≤ v.s.q i :=
  (h.shape.moduli _ (h.shape.limb i)).1

theorem Valid.bound (h : Valid v) (hi : i < v.s.count) (hk : k < v.bits) :
    v.start i+k < v.total :=
  Coord.pack (Coord.pack (Coord.unpack hi h.shape.stride) (Nat.mod_lt _ h.shape.degree)) hk

theorem digit_lt (v : Input) (i k : ℕ) : v.digit i k < 2 := by
  simp only [Input.digit]
  split <;> exact Nat.mod_lt _ (by decide)

theorem payload_lt (h : Valid v) (enc : v.encoded = true) (i : ℕ) : v.payload i < 2 := by
  unfold Input.payload Digits.pack
  rw [h.single enc]
  simp only [Finset.sum_range_one,pow_zero,mul_one]
  exact (Nat.mod_le ..).trans_lt (digit_lt ..)

/-- Horner evaluation with b unconsumed low bits. -/
def accumulate (v : Input) (i b x : ℕ) :=
  (x*2^b + Digits.pack 2 b (v.digit i)) % v.s.q i

theorem consume (v : Input) (i b x : ℕ) :
    accumulate v i b ((2*x+v.digit i b)%v.s.q i) = accumulate v i (b+1) x := by
  rw [accumulate,accumulate,Digits.pack,Digits.pack,Finset.sum_range_succ,
    ← Nat.mod_add_mod, Nat.mod_mul_mod, Nat.mod_add_mod,pow_succ]
  congr 1;ring

def adjust (s : Shape) (i : ℕ) :=
  let r := residual i s.degree (inverse s.degree)
  IntOp.choose 0 (neg64 s.degree) (IntOp.ltU 64 r s.degree)

def rawCoeff (s : Shape) (i : ℕ) :=
  let p := divWord i s.stride (inverse s.stride)
  let est := DoubleWord.high i (inverse s.degree)
  plus (plus (adjust s i) i) (low s.degree (minus p est))

def rawStart (v : Input) (i : ℕ) :=
  let p := divWord i v.s.stride (inverse v.s.stride)
  let x := plus (remAdd i v.s.degree) (low p v.s.degree)
  plus (low x v.bits) (B-1)

private theorem adjust_eq (hi : i < B) (h : v.s.Valid) :
    rawCoeff v.s i = v.coeff i%B := by
  simp only [rawCoeff,div_eq hi h.stride h.small.2.2.2.2.1]
  exact Mod64.foldRow hi h.degree h.small.2.2.1 (i/v.s.stride)

theorem start_eq (h : Valid v) (hi : i < v.s.count) :
    rawStart v i = plus (v.start i) (B-1) := by
  have b := hi.trans (h.limit.trans (by decide : 2^62 < B))
  simp only [rawStart,remAdd_eq b h.shape.degree h.shape.small.2.2.1,
    div_eq b h.shape.stride h.shape.small.2.2.2.2.1,Coord.plus_low]
  simp only [plus_eq,low_eq,base,
    Nat.mod_mul_mod,Nat.mod_add_mod]
  rfl

theorem packed_eq (h : Valid v) (hi : i < v.s.count) :
    plus (low v.bits (plus (rawCoeff v.s i) 1)) (B-1) = v.start i+(v.bits-1) := by
  have b := hi.trans (h.limit.trans (by decide : 2^62 < B))
  have k := h.bits
  have p := (h.bound hi (show v.bits-1 < v.bits by omega)).trans h.total
  rw [adjust_eq b h.shape]
  simp only [plus_eq,low_eq,base,Nat.mod_add_mod,Nat.mul_mod_mod]
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm v.bits]
  unfold Input.start at *
  omega

end SigabaNeo.Lattices.GPU.Runtime.Pack
