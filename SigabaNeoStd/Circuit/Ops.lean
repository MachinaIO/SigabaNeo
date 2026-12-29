import SigabaNeo.Trusted.Program

/-!
# Bit strings, sampling, ports and logic

These operations are total. Port elements are big-endian. Random bits are consumed from
left to right, starting with the most significant bit of the first element. The corresponding
certified machines live in the individual modules under `SigabaNeoStd.Circuit.Ops`.
-/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit

/-! ### Helpers -/

/-- Parameter `i`. -/
def par (ps : List ℕ) (i : ℕ) : ℕ := ps.getD i 0

/-- The elements of input port `i`. -/
def port (xs : List (List ℕ)) (i : ℕ) : List ℕ := xs.getD i []

/-- The single element of input port `i`. -/
def elem (xs : List (List ℕ)) (i : ℕ) : ℕ := (port xs i).headD 0

/-- A number from its bits, most significant first (`Program.ofBitsBE`). -/
def ofBits (bs : List Bool) : ℕ := Program.ofBitsBE bs

/-- `n` numbers of `w` bits read from a bit string, most significant bit first; missing bits are
`0`. -/
def chunks (n w : ℕ) (bs : List Bool) : List ℕ :=
  (List.range n).map fun k =>
    let c := (bs.drop (k * w)).take w
    ofBits (c ++ List.replicate (w - c.length) false)

/-- The bits of a list of `w`-bit numbers, most significant first. -/
def unchunk (w : ℕ) (xs : List ℕ) : List Bool := xs.flatMap (Component.bitsBE w)

/-- A bit string as elements of width `1`. -/
def bitsToNats (bs : List Bool) : List ℕ := bs.map Bool.toNat

/-- Elements of width `1` as a bit string (an element is `true` when nonzero). -/
def natsToBits (xs : List ℕ) : List Bool := xs.map (· != 0)

/-- `x`, or `n` elements cut and padded with zeros. -/
def fit (n : ℕ) (xs : List ℕ) : List ℕ := (xs ++ List.replicate n 0).take n

/-- A port of `count` elements of width `width`. -/
def pt (name : String) (count width : Size) : Port := { name, count, width }

/-- `Uniform⟨n, w⟩`: `n` uniform words of `w` bits. -/
def Uniform : Component where
  name := "Uniform"
  params := ["n", "w"]
  inputs := []
  outputs := [pt "x" "n" "w"]
  rand := .mul "n" "w"
  meaning ps _ cs := [chunks (par ps 0) (par ps 1) cs]

/-! ### Bit strings -/

/-- `Pack⟨n, w⟩`: `n` words of `w` bits from `n w` bits. -/
def Pack : Component where
  name := "Pack"
  params := ["n", "w"]
  inputs := [pt "x" (.mul "n" "w") 1]
  outputs := [pt "y" "n" "w"]
  meaning ps xs _ := [chunks (par ps 0) (par ps 1) (natsToBits (port xs 0))]

/-- `Unpack⟨n, w⟩`: the `n w` bits of `n` words of `w` bits. -/
def Unpack : Component where
  name := "Unpack"
  params := ["n", "w"]
  inputs := [pt "y" "n" "w"]
  outputs := [pt "x" (.mul "n" "w") 1]
  meaning ps xs _ := [fit (par ps 0 * par ps 1) (bitsToNats (unchunk (par ps 1) (port xs 0)))]

/-- The framing of a bit string (`Turing.MultiTapeTM.frame`): each bit preceded by `1`, then
`0`. -/
def frameBits (bs : List Bool) : List Bool := bs.flatMap (fun b => [true, b]) ++ [false]

/-- `Frame⟨n⟩`: the framing of `n` bits, `2 n + 1` bits. -/
def Frame : Component where
  name := "Frame"
  params := ["n"]
  inputs := [pt "x" "n" 1]
  outputs := [pt "y" (.add (.mul 2 "n") 1) 1]
  meaning ps xs _ := [bitsToNats (frameBits (natsToBits (fit (par ps 0) (port xs 0))))]

/-- `Const⟨w, c⟩`: the constant `c mod 2^w`. -/
def Const : Component where
  name := "Const"
  params := ["w", "c"]
  inputs := []
  outputs := [pt "y" 1 "w"]
  meaning ps _ _ := [[par ps 1 % 2 ^ par ps 0]]

/-! ### Word ports (for running a program inside a circuit) -/

/-- The bit string of a port region: the bits of its `w`-bit elements, cut at `l` when the port
has a length (`h = 1`). This is `Program.wordOf`. -/
def portWord (w h : ℕ) (x : List ℕ) (l : ℕ) : List Bool :=
  let bs := unchunk w x
  if h = 0 then bs else bs.take l

/-- `PortRead⟨c, w, h, L, W⟩`: the bit string of a region of `c` elements of `w` bits, cut at the
length `l` when `h = 1` (then `l` is the only element of the second input; for `h = 0` that port
is empty); as `L` bits (cut and padded with zeros) and its length `k` (modulo `2^W`). -/
def PortRead : Component where
  name := "PortRead"
  params := ["c", "w", "h", "L", "W"]
  inputs := [pt "x" "c" "w", pt "l" "h" "W"]
  outputs := [pt "y" "L" 1, pt "k" 1 "W"]
  meaning ps xs _ :=
    let c := par ps 0; let w := par ps 1; let h := par ps 2; let L := par ps 3; let W := par ps 4
    let bs := portWord w h (fit c (port xs 0)) (elem xs 1)
    [fit L (bitsToNats bs), [bs.length % 2 ^ W]]

/-- `PortWrite⟨c, w, L, W⟩`: the first region of `Program.wordIn` for a region of `c` elements of
`w` bits, from the first `k` of `L` bits; and the length `min k (c w)` written in the other
regions (modulo `2^W`). -/
def PortWrite : Component where
  name := "PortWrite"
  params := ["c", "w", "L", "W"]
  inputs := [pt "y" "L" 1, pt "k" 1 "W"]
  outputs := [pt "x" "c" "w", pt "l" 1 "W"]
  meaning ps xs _ :=
    let c := par ps 0; let w := par ps 1; let L := par ps 2; let W := par ps 3
    let bs := (natsToBits (fit L (port xs 0))).take (elem xs 1)
    [chunks c w bs, [min bs.length (c * w) % 2 ^ W]]

/-! ### Lazily sampled random functions -/

/-- A query word: the first `k` of `L` bits. -/
def queryWord (L : ℕ) (q : List ℕ) (k : ℕ) : List Bool := (natsToBits (fit L q)).take k

/-! ### Oracle ports and logic -/

/-- `LenRegion⟨c, w, W⟩`: a further region of `Program.wordIn` for a region of `c` elements of `w`
bits holding the length `k`: `k mod 2^w`, then zeros. -/
def LenRegion : Component where
  name := "LenRegion"
  params := ["c", "w", "W"]
  inputs := [pt "k" 1 "W"]
  outputs := [pt "x" "c" "w"]
  meaning ps xs _ :=
    let c := par ps 0; let w := par ps 1
    [(List.range c).map fun i => if i = 0 then elem xs 0 % 2 ^ w else 0]

/-- `QueryRead⟨c, w, h, v, L, W⟩`: the bit string of a region of `c` elements of `w` bits, cut at
the length `l` (the first element of a region of `h` elements of `v` bits) when `h ≠ 0`; as `L`
bits (cut and padded with zeros) and its length modulo `2^W`. This is `Program.wordOf` on the
first two regions of a word port. -/
def QueryRead : Component where
  name := "QueryRead"
  params := ["c", "w", "h", "v", "L", "W"]
  inputs := [pt "x" "c" "w", pt "l" "h" "v"]
  outputs := [pt "y" "L" 1, pt "k" 1 "W"]
  meaning ps xs _ :=
    let c := par ps 0; let w := par ps 1; let h := par ps 2; let L := par ps 4; let W := par ps 5
    let bs := portWord w h (fit c (port xs 0)) (elem xs 1)
    [fit L (bitsToNats bs), [bs.length % 2 ^ W]]

/-- `Lt⟨W⟩`: whether `a < b`. -/
def Lt : Component where
  name := "Lt"
  params := ["W"]
  inputs := [pt "a" 1 "W", pt "b" 1 "W"]
  outputs := [pt "c" 1 1]
  meaning _ xs _ := [[(decide (elem xs 0 < elem xs 1)).toNat]]

/-- `EqW⟨W⟩`: whether `a = b`. -/
def EqW : Component where
  name := "EqW"
  params := ["W"]
  inputs := [pt "a" 1 "W", pt "b" 1 "W"]
  outputs := [pt "c" 1 1]
  meaning _ xs _ := [[(decide (elem xs 0 = elem xs 1)).toNat]]

/-- `KeyEq⟨L, W⟩`: whether the bit strings `(q, k)` and `(key, len)` are equal: the same length,
and the same first `k` of their `L` bits. -/
def KeyEq : Component where
  name := "KeyEq"
  params := ["L", "W"]
  inputs := [pt "q" "L" 1, pt "k" 1 "W", pt "key" "L" 1, pt "len" 1 "W"]
  outputs := [pt "c" 1 1]
  meaning ps xs _ :=
    let L := par ps 0
    [[(decide (elem xs 1 = elem xs 3) &&
      queryWord L (port xs 0) (elem xs 1) == queryWord L (port xs 2) (elem xs 3)).toNat]]

/-- `And`: `a ∧ b` on bits. -/
def And : Component where
  name := "And"
  params := []
  inputs := [pt "a" 1 1, pt "b" 1 1]
  outputs := [pt "c" 1 1]
  meaning _ xs _ := [[(elem xs 0 != 0 && elem xs 1 != 0).toNat]]

/-- `Or`: `a ∨ b` on bits. -/
def Or : Component where
  name := "Or"
  params := []
  inputs := [pt "a" 1 1, pt "b" 1 1]
  outputs := [pt "c" 1 1]
  meaning _ xs _ := [[(elem xs 0 != 0 || elem xs 1 != 0).toNat]]

/-- `AndNot`: `a ∧ ¬b` on bits. -/
def AndNot : Component where
  name := "AndNot"
  params := []
  inputs := [pt "a" 1 1, pt "b" 1 1]
  outputs := [pt "c" 1 1]
  meaning _ xs _ := [[(elem xs 0 != 0 && !(elem xs 1 != 0)).toNat]]

/-- `Mux⟨n, w⟩`: `a` if the bit `c` is set, else `b`. -/
def Mux : Component where
  name := "Mux"
  params := ["n", "w"]
  inputs := [pt "c" 1 1, pt "a" "n" "w", pt "b" "n" "w"]
  outputs := [pt "y" "n" "w"]
  meaning ps xs _ :=
    let n := par ps 0
    [if elem xs 0 != 0 then fit n (port xs 1) else fit n (port xs 2)]

/-- `Inc⟨W⟩`: `a + 1 mod 2^W`. -/
def Inc : Component where
  name := "Inc"
  params := ["W"]
  inputs := [pt "a" 1 "W"]
  outputs := [pt "b" 1 "W"]
  meaning ps xs _ := [[(elem xs 0 + 1) % 2 ^ par ps 0]]

end SigabaNeo.Circuit.Ops
