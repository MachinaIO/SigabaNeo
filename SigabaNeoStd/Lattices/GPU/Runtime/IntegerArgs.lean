import SigabaNeoStd.Lattices.GPU.Runtime.Scratch
import SigabaNeoStd.Lattices.GPU.Runtime.MixedWide
import SigabaNeoStd.Lattices.GPU.Runtime.WideQuotient
import SigabaNeoStd.Lattices.GPU.Runtime.Digits
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeIntegers

namespace SigabaNeo.Lattices.GPU.Runtime.Integers
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3700000

open Regs Reduction DoubleWord
local notation "B" => (2^64 : ℕ)
abbrev code := integers_kernel.body

/-! Arbitrary-length unsigned coefficients, with a zero sign word.
A gather may repeat indices. An out-of-range index produces a zero record.
Decoding first multiplies by the plaintext modulus, rounds and reduces.
The optional Boolean result reports whether that residue is nonzero. -/

structure Input where
  s : Shape
  x : ℕ → ℕ
  src : ℕ → Mixed.Entry
  start : ℕ
  length : ℕ
  gather : Bool
  indices : ℕ → ℕ
  decode : Bool
  boolean : Bool
  words : ℕ
  plaintext : ℕ

namespace Input
variable (v : Input)
abbrev arity := v.gather.toNat+1
def work := v.s.polys*v.length
def count := v.work*(v.words+1)
def header := [v.start,v.length,v.gather.toNat,v.decode.toNat,v.boolean.toNat,
  v.words,inverse v.length]
def multiplier := if v.decode then
  List.ofFn fun j : Fin v.words => Digits.digit B v.plaintext j else []
def args := v.header ++ Mixed.table v.src v.s.limbs ++ v.multiplier
def positions : Buffer := ⟨8,v.length,v.indices⟩
def call : Invocation v.arity where
  work := v.work
  params := v.s.params v.args
  inputs := fun k => if k.val = 0 then v.s.matrix v.x else v.positions
  count := v.count
  width := 8
  scratch := 8*(v.work*v.s.limbs)

def poly (i : ℕ) := i/v.length
def pos (i : ℕ) :=
  if v.gather then v.positions.get (i%v.length) else i%v.length+v.start
def baseAt (i : ℕ) := v.poly i*v.s.stride+v.pos i
def stream (i : ℕ) := Mixed.series v.s v.x v.src 0 (v.baseAt i)
def q (k : ℕ) := v.s.modulus (v.src k).index
def raw (i k : ℕ) := (v.stream i).raw k
def digit (i k : ℕ) := (v.stream i).digit k

def rounded (i : ℕ) := (v.stream i).rounded v.plaintext v.s.limbs
def decoded (i : ℕ) := if v.boolean then (decide (v.rounded i ≠ 0)).toNat else v.rounded i
def magnitude (i : ℕ) :=
  if v.pos i < v.s.degree then
    if v.decode then v.decoded i else (v.stream i).value v.s.limbs
  else 0
def owner (u : ℕ) := u/(v.words+1)
def field (u : ℕ) := u%(v.words+1)
def value (u : ℕ) :=
  if v.field u = 0 then 0 else Digits.digit B (v.magnitude (v.owner u)) (v.field u-1)

def out (i : ℕ) := i*(v.words+1)
def buf (i : ℕ) := i*v.s.limbs
def temp (i u : ℕ) := ∃ k < v.s.limbs, u = Storage.slot (v.buf i) 1 k
def own (i : ℕ) := Storage.own v.call v.owner v.temp i
def access (i : ℕ) := Storage.access (v.own i)
def origin := plus (low v.s.limbs 3) 16
def argsPtr (a : ℕ) := plus a (scaled (low v.s.limbs 3) 3)
def factorPtr := plus v.origin (low v.s.limbs 3)

def regs (v : Input) (L : PtxHeapLayout v.arity 1) (i : ℕ) : Bindings :=
  [(24,i),(29,v.work),(37,v.call.step),
    (8,L.scratchAddr),(9,L.paramsAddr),(10,v.s.degree),(11,v.s.limbs),
    (15,plus (v.argsPtr L.paramsAddr) 72),(16,v.words),(17,v.origin),(28,v.length),
    (31,v.start),(32,inverse v.length),(33,v.s.width),(34,L.outViewsDescAddr),
    (38,v.factorPtr),(39,plus (v.argsPtr L.paramsAddr) 104),
    (40,0),(41,0),(42,L.inViewsDescAddr)]

def cycle (v : Input) (L : PtxHeapLayout v.arity 1) : Cycle :=
  ⟨40,988,987,782,v.regs L⟩

end Input

variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout v.arity 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i : ℕ}

structure Valid (v : Input) : Prop where
  shape : v.s.Valid
  length : 0 < v.length
  words : 0 < v.words
  index : ∀ k < v.s.limbs, (v.src k).index < v.s.limbs
  start : v.start < B
  range : v.gather = false → v.start+v.length ≤ B
  target : v.decode = true → 0 < v.plaintext ∧ v.plaintext < B^v.words
  bound : v.count < 2^62

namespace Valid
variable {i j k : ℕ}

theorem pos (h : Valid v) : 0 < v.work := Nat.mul_pos h.shape.polys h.length
theorem limit (h : Valid v) : v.call.work < 2^62 :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos v.words)).trans_lt h.bound
theorem small (h : Valid v) : v.words+1 < B ∧ v.length < B :=
  ⟨(Nat.le_mul_of_pos_left _ h.pos).trans_lt (h.bound.trans (by decide)),
    (Nat.le_mul_of_pos_left _ h.shape.polys).trans_lt (h.limit.trans (by decide))⟩
theorem i64 (h : Valid v) (hi : i < v.work) : i < B := hi.trans (h.limit.trans (by decide))
theorem pos64 (h : Valid v) (i : ℕ) : v.pos i < B := by
  rw [Input.pos];split
  · exact Buffer.fits v.positions _
  · rename_i no
    have := h.range (by simpa using no)
    have := Nat.mod_lt i h.length
    omega

theorem poly (h : Valid v) (hi : i < v.work) : v.poly i < v.s.polys := Coord.unpack hi h.length
theorem q (h : Valid v) (hk : k < v.s.limbs) : 0 < v.q k ∧ v.q k ≤ B :=
  Mixed.moduli h.shape (h.index _ hk)

theorem stream (h : Valid v) (i : ℕ) : (v.stream i).Positive v.s.limbs :=
  fun _ hk => (h.q hk).1

theorem src (h : Valid v) (hi : i < v.work) (ok : v.pos i < v.s.degree) (hk : k < v.s.limbs) :
    (v.src k).index*v.s.degree+v.baseAt i < v.s.count :=
  Mixed.address (h.poly hi) (h.index _ hk) ok

theorem idx (_h : Valid v) (hi : i < v.work) (hj : j ≤ v.words) :
    v.out i+j < v.count := Coord.pack hi (Nat.lt_succ_of_le hj)

theorem owner (_h : Valid v) (k : ℕ) (hk : k < v.call.count) :
    v.owner k < v.call.work := Coord.unpack hk (Nat.succ_pos _)

theorem separate (_h : Valid v) (i : ℕ) (_ : i < v.call.work) (j : ℕ) (_ : j < v.call.work)
    (k : ℕ) (u : v.temp i k) (w : v.temp j k) : i = j := by
  obtain ⟨a,ha,rfl⟩ := u
  obtain ⟨b,hb,e⟩ := w
  simp only [Storage.slot,Input.buf,mul_one] at e
  rw [← Coord.packedDiv i ha,e,Coord.packedDiv _ hb]

end Valid

end SigabaNeo.Lattices.GPU.Runtime.Integers
