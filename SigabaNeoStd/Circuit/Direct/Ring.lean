import SigabaNeoStd.Circuit.Direct.Words

/-! Coefficient arithmetic for negacyclic rings modulo 2^k - 1. -/
namespace SigabaNeo.Circuit.Direct.Block
set_option autoImplicit false

def canon (k : Nat) :=
  seq (pair 1 (inv (all k)) (wire 0)) (mask k)

def modular (k : Nat) (op : Block) :=
  seq (pair (2*k) (wire 0) (wires fun _ => .lit true)) op

def plusQ (k : Nat) := modular k (addMod k)
def minusQ (k : Nat) := modular k (subMod k)

/-- Since 2^k = 1 modulo q, add the two halves of the product. The high
half is strictly below q and the low half is at most q. -/
def timesQ (k : Nat) := seq (mul k (2*k)) (plusQ k)
def negateQ (k : Nat) := binary k (minusQ k) (constant 0) (wire 0)
def signedQ (k : Nat) := seq (pair 1 (wire 0)
  (pair k (seq (wire 1) (negateQ k)) (wire 1))) (mux k)

def ringAdd (n k : Nat) (subtract : Bool) :=
  batch n k (fun i => append k (pins (i*k)) (pins ((n+i)*k)))
    (seq (batch 2 k (fun j => pins (j*k)) (canon k))
      (if subtract then minusQ k else plusQ k))

/-- Each output coefficient folds over the n pairs contributing to it.
A wrap past X^n negates the product. The sign is a public routing bit. -/
def convolution (n k : Nat) :=
  batch n k (fun i j =>
    let a := j/(2*k+1)
    let b := j%(2*k+1)
    if b = 0 then .lit (a > i) else if b ≤ k then .input (a*k+b-1)
    else .input ((n+(i+n-a)%n)*k + (b-k-1)))
    (fold n k (constant 0) (fun j => pins (j*(2*k+1)))
      (binary k (plusQ k) (wire 0)
        (seq (pair 1 (wire k) (seq (wire (k+1)) (timesQ k))) (signedQ k))))

def ringDot (m n k : Nat) :=
  let r := n*k
  fold m r (constant 0) (fun j => pins (2*j*r))
    (seq (pair r (wire 0) (seq (wire r) (convolution n k)))
      (batch n k (fun i => append k (pins (i*k)) (pins (r+i*k))) (plusQ k)))

def matMulT (m d p n k : Nat) :=
  let r := n*k
  batch (m*p) r (fun i j =>
    let t := j/r/2
    let offset := if j/r%2 = 0 then i/p*d+t else m*d+i%p*d+t
    .input (offset*r+j%r)) (ringDot d n k)

def vecMat (m d n k : Nat) :=
  let r := n*k
  batch d r (fun i j =>
    let t := j/r/2
    let offset := if j/r%2 = 0 then t else m+t*d+i
    .input (offset*r+j%r)) (ringDot m n k)

/-- Compute each base product once. Multiplication by 2^j is a cyclic
permutation within each canonical Mersenne residue. -/
def scaleG (m n k : Nat) :=
  let r := n*k
  seq (batch (m*2) r (fun i => append r (pins (i/2*r)) (pins ((m+i%2)*r)))
    (convolution n k))
    (wires fun i => .input (i/r/k*r + i%r/k*k + (i%k+k-i/r%k)%k))

def digits (m n k : Nat) (transpose : Bool) :=
  seq (batch ((if transpose then 2*m else m)*n) k (fun i => pins (i*k)) (canon k))
    (wires fun j =>
      let c := j/k
      let t := c/n
      let a := if transpose then t/k%2*m + t/k/2 else t/k
      if j%k = 0 then .input ((a*n+c%n)*k+t%k) else .lit false)

def rotBlocks (w n k s neg : Nat) : Block :=
  let e := if neg = 1 then w-s else s
  wires fun j => .input ((j/(n*k)+w-e%w)%w*(n*k)+j%(n*k))

/-- A public signed cyclic rotation. -/
def rotate (n k e : Nat) : Block :=
  batch n k (fun i =>
    let a := (i+n-e%n)%n
    append 1 (fun _ => .lit ((a+e)%(2*n) ≥ n)) (pins (a*k))) (signedQ k)

/-- A monomial with a secret exponent. Select one rotation per exponent bit. -/
def monomial (n k : Nat) (m : Nat) : Nat → Block
  | 0 => constant (if k > 1 then 1 else 0)
  | b+1 =>
    let r := n*k
    bind r (monomial n k m b) <|
      seq (pair 1 (wire (r+b)) (pair r (rotate n k (m*2^b)) (wire 0))) (mux r)

/-- Handle non-permutation exponents as well. The generator and the
source index are public. No secret selects an address here. -/
def automorphism (m n k w j neg : Nat) :=
  let e := if neg = 1 then w-j else j
  let g := 1+2*n/w
  batch (m*n) k (fun i b =>
    let a := b/(k+2)
    let v := b%(k+2)
    let t := (g^e*a)%(2*n)
    if v = 0 then .lit (t%n = i%n)
    else if v = 1 then .lit (t ≥ n)
    else .input ((i/n*n+a)*k+(v-2)))
    (fold n k (constant 0) (fun a => pins (a*(k+2))) <|
      binary k (plusQ k) (wire 0) <|
        seq (pair 1 (wire k) (seq (pair 1 (wire (k+1)) (seq (wire (k+2)) (canon k)))
          (signedQ k))) (mask k))

def magnitude (k : Nat) :=
  seq (canon k) (seq (pair 1 (wire (k-1)) (wire 0)) (signedQ k))

def inBox (n k b c : Nat) :=
  let bound := wires fun i => .lit (c < b-1 ∧ i < b-1 ∧ i ≠ c)
  if b-1 > k ∧ c < b-1 then constant 1 else
  seq (batch n 1 (fun i => pins (i*k))
    (inv (binary k (lt k) bound (magnitude k)))) (all n)

def decode (k : Nat) :=
  if k = 0 then constant 1 else
  inv (binary k (lt k) (magnitude k) (wires fun i => .lit (i = k-2)))

def encBit (k : Nat) :=
  wires fun i => if k > 1 ∧ i = k-1 then .input 0 else .lit false

def sampleBit (n k : Nat) :=
  wires fun i => if k > 1 ∧ i%(n*k) = 0 then .input (i/(n*k)) else .lit false

def sampleU (n k : Nat) :=
  seq (reverseWords k) (batch n k (fun i => pins (i*k)) (canon k))

def sampleWide (n k b : Nat) (box : Bool) :=
  let base := seq (pair b (reverseWords b) (wires fun _ => .lit true)) (rem b k)
  batch n k (fun i => pins (i*b)) (if box then
    binary k (minusQ k) base (wires fun i => .lit (k > 1 ∧ i = (b-1)%k)) else base)

def sampleCBD (n k eta : Nat) :=
  let w := eta.log2+1
  let count := seq (pair w (popcount w eta) (wires fun _ => .lit true)) (rem w k)
  batch n k (fun i => pins (2*eta*i))
    (binary k (minusQ k) count (seq (wire eta) count))

/-- The scalar value of one table word, embedded as a constant polynomial. -/
def lutScalar (k e : Nat) :=
  seq (seq (pair e (wire 0) (wires fun _ => .lit true)) (rem e k))
    (wires (append k (pins 0) (literal 0)))

/-- Select the table value or the monomial with that exponent. -/
def lutBase (n k b e : Nat) :=
  let w := 2^b
  let r := n*k
  batch w r (fun i => append 1 (pins (w*e)) (pins (i*e)))
    (seq (pair 1 (wire 0) (seq (wire 1) (pair r (lutScalar k e) (monomial n k 1 e)))) (mux r))

/-- Substitute into the reduced monomial. Its sign is preserved even when
the exponent is even and the substitution need not be multiplicative. -/
def lutRotation (n w j i : Nat) :=
  let p := 2*n-i
  (1+2*n/w)^j*(p%n)+n*(p/n)

def lutRoute (n k w z : Nat) : Route := fun v =>
  let i := v/(k+1)
  let rot := lutRotation n w (z/n) i
  let a := (z%n+n-rot%n)%n
  if v%(k+1) = 0 then .lit ((rot+a)%(2*n) ≥ n)
  else .input (i*(n*k)+a*k+v%(k+1)-1)

/-- Build the selected monomial or constant once per table entry. Each
public substitution just supplies a signed rotation of these coefficients. -/
def lutCoefs (n k b e : Nat) :=
  let w := 2^b
  seq (lutBase n k b e) <| batch (w*n) k (lutRoute n k w)
    (seq (fold w k (constant 0) (fun i => pins (i*(k+1)))
      (binary k (plusQ k) (wire 0) (seq (wire k) (signedQ k))))
      (wires fun i => .input ((i+k-(k-b)%k)%k)))

end SigabaNeo.Circuit.Direct.Block
