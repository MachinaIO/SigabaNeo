import Mathlib.Data.ZMod.Basic
import SigabaNeoStd.Machines.Prog.Arith

/-!
# Fixed tapes for the finite scalar Gaussian

All fields are big-endian. A proposal has a sign, a magnitude and independent
tests of the leading magnitude bits. Testing just those bits keeps the cost
of the comparisons independent of the low part of the proposal. A negative
sign sends m to -1-m. This gives two disjoint ranges including a single zero.

An exponential test accepts on an even initial run of successes. A success
uses two uniforms below the threshold and a third below the preceding rank.
Each test has its own fixed slice, including the unused suffix after a stop.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12.Dyadic

open SigabaNeo.Tape

def tripleBits (h : ℕ) := h + h + h

def testBits (x : ℕ) := 4*x * tripleBits (2*x)

def magnitudeBits (x : ℕ) := x*x + 2*x

def attemptBits (x : ℕ) := 1 + magnitudeBits x + x * testBits x

def tapeBits (x : ℕ) := 8*x*x * attemptBits x

def evenRun (h m : ℕ) : ℕ → ℕ → List Bool → Bool
  | 0, _, _ => true
  | j+1, a, cs =>
    let u := bitsVal (cs.take h)
    let v := bitsVal ((cs.drop h).take h)
    let r := bitsVal ((cs.drop (h+h)).take h)
    if u < m ∧ v < m ∧ r < a then
      !(evenRun h m j r (cs.drop (tripleBits h)))
    else true

def tests (x m : ℕ) : ℕ → List Bool → Bool
  | 0, _ => true
  | i+1, cs =>
    evenRun (2*x) m (4*x) (2^(2*x)) (cs.take (testBits x)) &&
      tests x m i (cs.drop (testBits x))

def attemptVal (x : ℕ) (cs : List Bool) : Option ℤ :=
  let mag := cs.tail.take (magnitudeBits x)
  let high := bitsVal (mag.take (2*x))
  if tests x high x (cs.drop (1 + magnitudeBits x)) then
    some (if cs.headD false then -1 - (bitsVal mag : ℤ) else (bitsVal mag : ℤ))
  else none

def readAttempts (x : ℕ) : ℕ → List Bool → ℤ
  | 0, _ => 0
  | n+1, cs =>
    match attemptVal x (cs.take (attemptBits x)) with
    | some z => z
    | none => readAttempts x n (cs.drop (attemptBits x))

def readTape (x : ℕ) (cs : List Bool) : ℤ := readAttempts x (8*x*x) cs

/-- Reduce the signed sample from one coefficient tape. -/
def coeff (q X : ℕ) (cs : List Bool) : ZMod q := (readTape X cs : ZMod q)

end SigabaNeo.Lattices.Trapdoor.MP12.Dyadic
