import SigabaNeoStd.Circuit.Direct.Words

/-! Length-delimited input and table decoding. -/
namespace SigabaNeo.Circuit.Direct.Block
set_option autoImplicit false

def limit (w n : Nat) :=
  if n ≥ 2^w-1 then wire 0 else
  seq (pair 1 (before w n) (pair w (constant n) (wire 0))) (mux w)

/-- Input is a string followed by its length. -/
def pad (n w : Nat) :=
  batch n 1 (fun i => append 1 (pins i) (append w (literal i) (pins n)))
    (band (wire 0) (seq (wire 1) (lt w)))

def padded (n w : Nat) :=
  let d := max w (n.log2+1)
  via (append (n+w) (pins 0) (literal 0)) (pad n d)

/-- The input layout is close, tag, active, pending, open, word count,
start, stop, input bit, index, length. All uses share the three flags. -/
def fieldAdvance (w j : Nat) :=
  let cnt := wire 5
  let index := wire (5+3*w+1)
  let bit := wire (5+3*w)
  let count := binary w (add w) cnt (pair 1 (wire 0) (constant 0))
  let update := fun (target : Nat) (val old : Block) =>
    seq (pair 1 (band (wire 0) (seq cnt (isValue w target))) (pair w val old)) (mux w)
  let start := if j = 0 then constant 0 else
    update (j-1) (binary w (add w) index (constant 1)) (wire (5+w))
  let stop := update j index (wire (5+2*w))
  let pending := choose (wire 2) (band (inv (wire 3)) bit) (wire 3)
  let opened := choose (wire 1) bit (wire 4)
  pair 1 pending (pair 1 opened (pair w count (pair w start stop)))

/-- A pending bit waits for the data after a tag. An open field still
needs a terminator, even if its last data bit has already been read. -/
def fieldStep (w j : Nat) :=
  let s := 2+3*w
  bind 1 (binary w (lt w) (wire (s+1)) (wire (s+1+w))) <|
    bind 1 (band (wire 0) (inv (wire 1))) <|
      bind 1 (band (wire 0) (inv (wire (2+s)))) (fieldAdvance w j)

def fieldScan (n v w j : Nat) :=
  fold n (2+3*w) (constant 0)
    (fun i => append 1 (pins i) (append w (literal i) (append v (pins n) (literal 0))))
    (fieldStep w j)

def fieldOutput (n v w m exact : Nat) :=
  let sizeOK := if exact = 1 then isValue w m else
    if m ≥ 2^w-1 then constant 1 else inv (before w m)
  let ok := band (wire 0) (seq (wire 1) sizeOK)
  let data := via (append m (fun i =>
    if 2*i+1 < n then .input (1+w+2*i+1) else .lit false) (pins 1)) (padded m w)
  seq (pair 1 ok (pair m data (pair v (wire 1) (constant 1)))) (mask (m+v+1))

def fieldParse (n v w count m exact : Nat) :=
  let s := 2+3*w
  let valid := band (inv (bor (wire 0) (wire 1))) (seq (wire 2) (isValue w count))
  let len := seq (binary w (sub w) (wire (2+2*w)) (wire (2+w))) (wire 1)
  let off := seq (pair n (wire s) (wire (2+w))) (shiftRight n w)
  seq (pair 1 valid (pair w (pair (w-1) len (constant 0)) off)) (fieldOutput n v w m exact)

def field (n v count j m exact : Nat) :=
  if j ≥ count ∨ count > n then constant 0 else
  let w := max v (n.log2+1)
  bind (2+3*w) (fieldScan n v w j) (fieldParse n v w count m exact)

/-- Low bits of a canonical address select the state. The quotient
selects the symbol, reduced modulo 256. These are public indices. -/
def address (s i : Nat) := s * (i/s%256) + i%s

def tableInput (n v : Nat) :=
  pair n (padded n v) (seq (wire n) (limit v n))

/-- Reconstruct the canonical table from a zero-extended input. The final
layer stores one bit per address, not a state index. -/
def tableCanonical (s a t n : Nat) :=
  let r := 2^a
  let d := t*r*a
  let raw := wires fun i => if i < n then .input i else .lit false
  seq raw <| pair d
    (batch (t*r) a (fun i => pins ((i/r*r + address s (i%r))*a))
      (reduceBy a a s))
    (wires fun i => .input (d+address s i))

def tableCheck (l n v : Nat) :=
  if l > n then constant 0 else
  band (seq (wire (l+n)) (isValue v l))
    (via (append l (pins 0) (pins l)) (eq l))

/-- Project the requested entry width, including truncation or zero extension. -/
def tableEntries (s a b t : Nat) :=
  let r := 2^a
  let w := 2^b
  let d := t*r*a
  wires fun i =>
    let layer := i/b/w
    let u := address s (i/b%w)
    if layer = t then if i%b = 0 then .input (d+u) else .lit false
    else if i%b < a then .input ((layer*r+u)*a+i%b) else .lit false

def table (s b t n v : Nat) :=
  if s = 0 ∨ t = 0 then constant 0 else
  let a := (s*256-1).log2+1
  let r := 2^a
  let l := (t-1)*r*a+r
  let mode := wires fun i => .lit (i+1 = t)
  seq (tableInput n v) (bind l (tableCanonical s a (t-1) n)
    (pair 1 (tableCheck l n v) (pair (t*2^b*b) (tableEntries s a b (t-1)) mode)))

/-- Read a region and retain the original logical length even when
the destination data bus is shorter. -/
def portRead (c w h v l : Nat) :=
  let n := c*w
  let data := seq (reverseWords w) (wires (append n (pins 0) (literal 0)))
  if h = 0 then pair l data (constant n) else
  let len := seq (wire n) (limit v n)
  pair l (seq (pair l data (wire n)) (padded l v))
    (seq len (wires (append v (pins 0) (literal 0))))

def portWrite (c w l v : Nat) :=
  let n := c*w
  let data := seq (padded l v) (via (append l (pins 0) (literal 0)) (reverseWords w))
  pair n data (seq (wire l) (limit v (min n l)))

def keyEq (l w : Nat) :=
  band (binary w (eq w) (wire l) (wire (2*l+w)))
    (binary l (eq l) (padded l w) (seq (wire (l+w)) (padded l w)))

def decodeLR (l w : Nat) :=
  let used := wire (l+w)
  if l < 6 then pair 2 (constant 0) used else
  let tags := via (fun i => .input (if i = 0 then 0 else if i = 1 then 2 else
    if i = 2 then 3 else 5)) (isValue 4 5)
  let good := band (inv used) (band tags (seq (wire l) (seq (limit w l) (isValue w 6))))
  let msg := choose (wire (l+w+1)) (wire 4) (wire 1)
  bind 1 good <| pair 1 (wire 0) (pair 1 (band (wire 0) (seq (wire 1) msg))
    (bor (wire 0) (wire (l+w+1))))

/-- Split one frame from a zero-padded stream. Once a terminator is
seen, retain the remainder even if a later tag bit is set. -/
def unframe (n : Nat) :=
  let w := (n+1).log2+1
  let len := fold ((n+1)/2) (w+1) (constant 1) (fun i => pins (2*i))
    (bind 1 (band (wire 0) (wire (w+1))) <|
      pair 1 (wire 0) (binary w (add w) (wire 2) (pair 1 (wire 0) (constant 0))))
  let splitAt := pair 1 (constant 1) (wire 1)
  let left := via (append n (fun i => if 2*i+1 < n then .input (w+1+2*i+1) else .lit false)
    (pins 1)) (padded n w)
  let rest := seq (pair n (wire (w+1)) splitAt) (shiftRight n w)
  bind (w+1) len (pair n left rest)

/-- Keep each decoded word and feed only the remaining stream to
the next copy of the decoder. -/
def frames (n width : Nat) : Nat → Block
  | 0 => constant 0
  | count+1 => seq (unframe n) (pair width
      (wires (append n (pins 0) (literal 0))) (seq (wire n) (frames n width count)))

def parseSample (m d k n v : Nat) :=
  let rows := seq (frames n n m) (batch m (d*k) (fun i => pins (i*n)) (frames n k d))
  seq (padded n v) (seq (unframe n)
    (pair (m*d*k) rows (seq (wire n) (frames n k m))))

end SigabaNeo.Circuit.Direct.Block
