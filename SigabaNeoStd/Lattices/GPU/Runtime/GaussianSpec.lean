import SigabaNeoStd.Lattices.GPU.Runtime.GaussianArgs

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4600000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

/-! Integer and fractional parts of the exact exponent. Letting a grow
past the number of possible continuation tests would only cause needless
shifts. Such a draw still evaluates the tests until rejection or exhaustion. -/

structure Ratio where
  whole : ℕ
  rem : ℕ

def Ratio.quotient (x b : ℕ) : Ratio := ⟨x/b,x%b⟩
def Ratio.twice (r : Ratio) (b : ℕ) : Ratio :=
  let bit := decide (b ≤ 2*r.rem)
  ⟨2*r.whole+bit.toNat,if bit then 2*r.rem-b else 2*r.rem⟩

def Ratio.shift (b cap : ℕ) (r : Ratio) : ℕ → Ratio
  | 0 => r
  | n+1 => if cap < r.whole then r else shift b cap (r.twice b) n

namespace Input
def fits (v : Input) (x : ℕ) := decide (v.precision < 64) &&
  decide (x ≤ (B-1)/2^v.precision)
def square (v : Input) (x : ℕ) :=
  if v.fits x then (x*2^v.precision)*(x*2^v.precision) else x*x
def shifts (v : Input) (x : ℕ) := if v.fits x then 0 else 2*v.precision
def ratio (v : Input) (x cap : ℕ) :=
  Ratio.shift v.denom cap (.quotient (v.square x) v.denom) (v.shifts x)

def units (v : Input) (i : ℕ) (c : Cursor) : ℕ → Draw
  | 0 => ⟨1,c,true⟩
  | n+1 =>
    let u := v.unit i c
    if u.value = 0 then u else v.units i u.cur n

def accept (v : Input) (i x k : ℕ) (c : Cursor) :=
  let cap := v.budget c+k
  let a := v.ratio x cap
  let test := v.units i c (min a.whole (cap+1)+1-k)
  if test.value = 0 then test else v.exponential i a.rem test.cur

/-- The sign is drawn separately. Negative zero and out-of-range
magnitudes are rejected before applying the exponential test. -/
def outside (x : ℕ) (negative : Bool) :=
  (decide (x=0) && negative) || decide ((if negative then 2^63 else 2^63-1) < x)
def far (v : Input) (x : ℕ) :=
  let y := x%v.center
  decide (v.bound < y) && (decide (v.center%B = 0) || decide (v.bound < v.center-y))
def signed (x : ℕ) (negative : Bool) := if negative then (B-x)%B else x

def lengthDraw (v : Input) (i : ℕ) (c : Cursor) : Draw :=
  if v.box then ⟨1,c,true⟩ else v.runLength i c
def magnitude (v : Input) (i : ℕ) (k : Draw) : Draw :=
  if v.box then v.below i (v.bound+1) k.cur
  else
    let j := v.read i k.cur v.scale
    ⟨j.value+k.value*2^v.scale,j.cur,k.ok && j.ok⟩
def candidate (v : Input) (i : ℕ) (k : Draw) : Draw :=
  let x := v.magnitude i k
  let z := v.read i x.cur 1
  let negative := decide (z.value ≠ 0)
  let ok := x.ok && z.ok
  if outside x.value negative || v.far x.value || !ok then ⟨0,z.cur,ok⟩
  else v.accept i x.value k.value z.cur

def attempt (v : Input) (i : ℕ) (c : Cursor) : Draw :=
  let k := v.lengthDraw i c
  if 2^(63-v.scale) < k.value then ⟨0,k.cur,k.ok⟩
  else v.candidate i k

def proposed (v : Input) (i : ℕ) (c : Cursor) :=
  let x := v.magnitude i (v.lengthDraw i c)
  signed x.value (decide ((v.read i x.cur 1).value ≠ 0))

def loop (v : Input) (i : ℕ) (c : Cursor) : ℕ → Option ℕ
  | 0 => none
  | n+1 =>
    let r := v.attempt i c
    if !r.ok then none
    else if r.value = 0 then v.loop i r.cur n
    else some (v.proposed i c)

def choice (v : Input) (i : ℕ) := v.loop i .empty v.attempts
def bad (v : Input) (i : ℕ) := (v.choice i).isNone
def word (v : Input) (i : ℕ) := (v.choice i).getD 0
abbrev value (v : Input) := v.fmt.value v.word

end Input
end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
