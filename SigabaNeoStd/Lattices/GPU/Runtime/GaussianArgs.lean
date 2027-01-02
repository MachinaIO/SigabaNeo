import SigabaNeoStd.Lattices.GPU.Runtime.SampleFormat
import SigabaNeoStd.Lattices.GPU.Runtime.CursorBits
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeGaussianSample

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5600000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
local notation "D" => (B*B)

/-! Variable-width Gaussian proposals. The exact scale is numerator divided
by 2^precision. A center modulus of 2^64 is represented by zero in the ABI.
A failed draw is never converted to an accepted coefficient. -/

abbrev code := gaussianSample_kernel.body

structure Input where
  s : Shape
  numerator : ℕ
  precision : ℕ
  bound : ℕ
  center : ℕ
  words : ℕ
  attempts : ℕ
  compact : Bool
  x : ℕ → ℕ

structure Valid (v : Input) : Prop where
  shape : v.s.Valid
  posNum : 0 < v.numerator
  numerator : v.numerator ≤ 2^63
  precision : 2*v.precision < 2^32
  bound : v.bound ≤ 2^63
  center : 0 < v.center
  centerMax : v.center ≤ B
  capacity : 64*v.words < 2^54
  attempts : 0 < v.attempts
  trials : v.attempts < B

structure Draw where
  value : ℕ
  cur : Cursor
  ok : Bool

def length (x : ℕ) := if x = 0 then 0 else x.log2+1
namespace Input

def scale (v : Input) := length (v.numerator-1)-v.precision
def denom (v : Input) := 2*v.numerator*v.numerator
def box (v : Input) := decide (v.bound < 2^v.scale) && decide (v.center%B = 0)
def args (v : Input) :=
  [v.numerator,v.precision,v.scale,v.bound,v.center%B,v.words,v.attempts,v.compact.toNat,
    (Wide.mu v.denom).1,(Wide.mu v.denom).2,inverse v.center]
def fmt (v : Input) : Sample.Format := ⟨v.s,v.compact,v.args,v.words,v.x⟩
abbrev call (v : Input) := v.fmt.call
def xs (v : Input) := coin v.x v.words
def budget (v : Input) (c : Cursor) := c.remaining v.words
def read (v : Input) (i : ℕ) (c : Cursor) (n : ℕ) : Draw :=
  if n ≤ v.budget c then ⟨c.take (v.xs i) n,c.after (v.xs i) n,true⟩ else ⟨0,c,false⟩

/-- Uniform on [0,limit) by rejection. Every retry consumes at least
one bit. The fuel includes one final check for exhaustion. -/
def retry (v : Input) (i limit : ℕ) (c : Cursor) : ℕ → Draw
  | 0 => ⟨0,c,false⟩
  | f+1 =>
    let r := v.read i c (length (limit-1))
    if r.ok && decide (limit ≤ r.value) then v.retry i limit r.cur f else r

def below (v : Input) (i limit : ℕ) (c : Cursor) :=
  if limit = 1 then (⟨0,c,true⟩ : Draw) else v.retry i limit c (v.budget c+1)

/-- The first failed continuation test fixes the parity. For exp(-1)
the initial test at index 1 always succeeds and needs no bits. -/
def unitFrom (v : Input) (i n : ℕ) (c : Cursor) : ℕ → Draw
  | 0 => ⟨0,c,false⟩
  | f+1 =>
    let r := v.below i n c
    if r.value ≠ 0 then ⟨n%2,r.cur,r.ok⟩
    else if r.ok then v.unitFrom i (n+1) r.cur f else ⟨0,r.cur,false⟩

def unit (v : Input) (i : ℕ) (c : Cursor) := v.unitFrom i 2 c (v.budget c+1)

def geometric (v : Input) (i k : ℕ) (c : Cursor) : ℕ → Draw
  | 0 => ⟨k,c,false⟩
  | f+1 =>
    let r := v.unit i c
    if r.value = 0 then ⟨k,r.cur,r.ok⟩ else v.geometric i (k+1) r.cur f

def runLength (v : Input) (i : ℕ) (c : Cursor) :=
  v.geometric i 0 c (v.budget c+1)

/-- Compare a uniform binary fraction, one bit at a time, with a/b.
The caller supplies a strictly smaller numerator for the fractional test. -/
def fraction (v : Input) (i a : ℕ) (c : Cursor) (ok : Bool) : ℕ → Draw
  | 0 => ⟨0,c,false⟩
  | f+1 =>
    if !ok || decide (a = 0) then ⟨0,c,ok⟩
    else
      let bit := decide (v.denom ≤ 2*a)
      let r := v.read i c 1
      if r.value = bit.toNat then
        v.fraction i (if bit then 2*a-v.denom else 2*a) r.cur r.ok f
      else ⟨bit.toNat,r.cur,r.ok⟩

def expFrom (v : Input) (i a n : ℕ) (c : Cursor) : ℕ → Draw
  | 0 => ⟨0,c,false⟩
  | f+1 =>
    let r := v.below i n c
    if r.value ≠ 0 then ⟨n%2,r.cur,r.ok⟩
    else
      let p := v.fraction i a r.cur r.ok (v.budget r.cur+2)
      if p.value = 0 then ⟨n%2,p.cur,p.ok⟩
      else if p.ok then v.expFrom i a (n+1) p.cur f else ⟨0,p.cur,false⟩

def exponential (v : Input) (i a : ℕ) (c : Cursor) :=
  v.expFrom i a 1 c (v.budget c+2)

end Input

variable {v : Input} {n : ℕ}

theorem length_lt (hn : n < B) : length n ≤ 64 := by
  rw [length];split
  · decide
  · exact (Nat.log2_lt ‹_›).mpr hn

theorem length_pos (hn : 0 < n) : 0 < length n := by
  simp [length,hn.ne']

theorem Valid.pos (h : Valid v) : 0 < v.fmt.work := Sample.Format.pos h.shape
theorem Valid.limit (h : Valid v) : v.fmt.work < 2^62 := Sample.Format.limit h.shape
theorem Valid.prec (h : Valid v) : v.precision < 2^32 := by have := h.precision;omega
theorem Valid.scale (h : Valid v) : v.scale ≤ 63 := by
  have b : v.numerator-1 < 2^63 := by have := h.numerator;omega
  unfold Input.scale length
  split
  · omega
  · have l := (Nat.log2_lt ‹v.numerator-1 ≠ 0›).mpr b;omega
theorem Valid.words (h : Valid v) : v.words < B := by have := h.capacity;omega
theorem Valid.denom (h : Valid v) : 0 < v.denom ∧ v.denom ≤ 2^127 := by
  have a := h.numerator
  exact ⟨Nat.mul_pos (Nat.mul_pos (by decide) h.posNum) h.posNum,
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 a) a).trans (by decide)⟩
theorem Valid.budget (h : Valid v) {c : Cursor} (ok : c.Valid v.words) : v.budget c < 2^55 := by
  have := h.capacity
  have := ok.avail
  unfold Input.budget Cursor.remaining Cursor.left;omega

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
