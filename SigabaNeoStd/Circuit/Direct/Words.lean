import SigabaNeoStd.Circuit.Direct.Basic

/-! Direct wiring, binary arithmetic and residues. -/
namespace SigabaNeo.Circuit.Direct
namespace Block

/-- Reverse each word independently at a big-endian interface. -/
def reverseWords (w : Nat) : Block :=
  .wires fun j => .input (j/w*w + (w-1-j%w))

def frame (n : Nat) : Block :=
  .wires fun j => if j ≥ 2*n then .lit false else if j%2 = 0 then .lit true else .input (j/2)

def binary (w : Nat) (op a b : Block) := seq (pair w a b) op
def sum (w n : Nat) := fold n w (constant 0) (fun i => pins (i*w)) (add w)

def popcount (w n : Nat) :=
  fold n w (constant 0) (fun i => append 1 (pins i) (literal 0)) (add w)

def cbd (n w eta : Nat) :=
  batch n w (fun i => pins (2*i*eta)) (binary w (sub w) (popcount w eta)
    (seq (wire eta) (popcount w eta)))

/-- Inputs a, b, q. Reduce once after an extended sum of two residues. -/
def addMod (w : Nat) :=
  seq (pair (w+1) (add w) (wires (append w (pins (2*w)) (literal 0)))) (correct (w+1))

def subMod (w : Nat) :=
  bind (w+1) (sub w) <|
    seq (pair w (wire 0) (seq (pair 1 (inv (wire w)) (wire (3*w+1))) (mask w))) (add w)

def mulMod (w : Nat) :=
  seq (pair (2*w) (mul w (2*w)) (wire (2*w))) (rem (2*w) w)

def mulAddMod (w : Nat) :=
  seq (pair w (wire 0) (pair w (seq (wire w) (mulMod w)) (wire (3*w)))) (addMod w)

/-- Inputs a, b, t, q. Share t*b between the two outputs. -/
def butterflyCT (w : Nat) :=
  seq (pair w (wire 0) (pair w (seq (wire w) (mulMod w)) (wire (3*w))))
    (pair w (addMod w) (subMod w))

def butterflyGS (w : Nat) :=
  let r := append (2*w) (pins 0) (pins (3*w))
  pair w (via r (addMod w)) (seq (pair w (via r (subMod w)) (wire (2*w))) (mulMod w))

/-- The validity bit is separate from the output values. -/
def residuesValid (w operands : Nat) :=
  seq (batch operands 1 (fun i => append w (pins (i*w)) (pins (operands*w))) (lt w))
    (all operands)

/-- A dot product of two contiguous regions. -/
def dot (n w : Nat) :=
  fold n w (constant 0) (fun i => append w (pins (i*w)) (pins ((n+i)*w)))
    (binary w (add w) (wire 0) (seq (wire w) (mul w w)))

def matVec (m n w : Nat) :=
  batch m w (fun i => append w (pins ((m*n+n+i)*w))
    (append (n*w) (pins (i*n*w)) (pins (m*n*w))))
    (binary w (add w) (wire 0) (seq (wire w) (dot n w)))

def bitDot (n w : Nat) :=
  fold n w (constant 0) (fun i => append 1 (pins (n*w+i)) (pins (i*w)))
    (binary w (add w) (wire 0) (seq (wire w) (mask w)))

def tMatVec (m n w : Nat) :=
  batch n w (fun j => append (m*w)
    (fun b => .input ((b/w*n+j)*w + b%w)) (pins (m*n*w))) (bitDot m w)

def maskDot (m w : Nat) :=
  binary w (add w) (bitDot m w) (wires fun i =>
    if i+1 = w then .input (m*w+m) else .lit false)

def decrypt (n w : Nat) :=
  if w = 0 then constant 0 else
  seq (binary w (add w) (binary w (sub w) (wire (2*n*w)) (dot n w))
    (constant (2^w/4))) (wire (w-1))

/-- Return x mod q for a public q. -/
def reduceBy (n w q : Nat) := seq (pair n (wire 0) (constant q)) (rem n w)

/-- A length comparator, including the case where i cannot fit. -/
def before (w i : Nat) :=
  if i ≥ 2^w then constant 0 else binary w (lt w) (constant i) (wire 0)

def isValue (w i : Nat) :=
  if i ≥ 2^w then constant 0 else binary w (eq w) (constant i) (wire 0)

/-- Shift a bus right by the following w-bit amount, padding with zeros. -/
def shiftRight (n : Nat) : Nat → Block
  | 0 => wire 0
  | w+1 =>
    bind n (shiftRight n w) <| via (append 1 (pins (2*n+w)) (append n
      (fun i => if i+2^w < n then .input (i+2^w) else .lit false) (pins 0))) (mux n)

end Block
end SigabaNeo.Circuit.Direct
