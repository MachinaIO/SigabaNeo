import SigabaNeoStd.Circuit.Direct.Ring

/-! Rejection sampling of a finite scalar Gaussian from a fixed tape.

Every coefficient owns a tape of 8x² attempts. An attempt holds a sign, a
big-endian magnitude of x² + 2x bits and x exponential tests. Each test has
4x triples of words of 2x bits. A triple succeeds if its first two words are
below the leading 2x bits of the magnitude and its third word is below the
third word of the preceding triple. A test accepts on an even initial run of
successes. The first accepted attempt gives the value. A negative sign sends
m to -1-m. Without an accepted attempt the value is zero. -/
namespace SigabaNeo.Circuit.Direct.Block
set_option autoImplicit false

/-- Read a big-endian field of w bits from its least significant bit and
pad it with zeros. -/
def bigEndian (offset w : Nat) : Route :=
  fun i => if i < w then .input (offset+(w-1-i)) else .lit false

def gaussMagnitude (x : Nat) := x*x + 2*x
def gaussTestBits (x : Nat) := 4*x * (2*x+2*x+2*x)
def gaussAttempt (x : Nat) := 1 + gaussMagnitude x + x * gaussTestBits x
def gaussTape (x : Nat) := 8*x*x * gaussAttempt x

/-- The test bus is the threshold of h bits followed by the triples. Step t
receives its two uniforms, the threshold, its rank and the preceding rank.
Both ranks have h+1 bits, as the first rank is compared with 2^h. -/
def gaussStepRoute (h t : Nat) : Route :=
  let p := h + t*(h+h+h)
  append h (bigEndian p h) <| append h (bigEndian (p+h) h) <| append h (pins 0) <|
    append (h+1) (bigEndian (p+h+h) h) <|
      if t = 0 then fun i => .lit (i = h) else bigEndian (p-h) h

def gaussStep (h : Nat) : Block :=
  band (via (append h (pins 0) (pins (2*h))) (lt h))
    (band (seq (wire h) (lt h)) (seq (wire (3*h)) (lt (h+1))))

/-- Compare all the triples at once. Then one NAND per step, from the last
step to the first, gives the parity of the initial run. -/
def gaussTest (x : Nat) : Block :=
  seq (batch (4*x) 1 (gaussStepRoute (2*x)) (gaussStep (2*x)))
    (fold (4*x) 1 (constant 1) (fun t => pins (4*x-1-t)) nand)

/-- All the tests of one attempt share the leading bits of its magnitude. -/
def gaussAccept (x : Nat) : Block :=
  seq (batch x 1 (fun i => append (2*x) (bigEndian 1 (2*x))
    (pins (1 + gaussMagnitude x + i*gaussTestBits x))) (gaussTest x)) (all x)

/-- Replace the sign and the magnitude of a later attempt by an accepted one. -/
def gaussChoose (x : Nat) : Block :=
  let w := 1 + gaussMagnitude x
  seq (pair 1 (seq (wire w) (gaussAccept x))
    (pair w (seq (wire w) (wires (append 1 (pins 0) (bigEndian 1 (gaussMagnitude x)))))
      (wire 0))) (mux w)

/-- Scan the attempts from the last to the first. -/
def gaussPick (x : Nat) : Block :=
  let n := 8*x*x
  fold n (1 + gaussMagnitude x) (constant 0) (fun j => pins ((n-1-j)*gaussAttempt x))
    (gaussChoose x)

/-- Reduce a sign and a magnitude of m bits to a residue modulo 2^k - 1.
The magnitude is reduced once and shared by both signs. -/
def gaussResidue (k m : Nat) : Block :=
  bind k (seq (pair m (wire 1) (wires fun _ => .lit true)) (rem m k)) <|
    seq (pair 1 (wire k)
      (pair k (binary k (minusQ k) (wires fun i => .lit (i ≠ 0)) (wire 0)) (wire 0))) (mux k)

def sampleGaussian (n k x : Nat) : Block :=
  batch n k (fun j => pins (j*gaussTape x))
    (seq (gaussPick x) (gaussResidue k (gaussMagnitude x)))

end SigabaNeo.Circuit.Direct.Block
