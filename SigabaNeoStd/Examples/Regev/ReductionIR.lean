import SigabaNeoStd.Examples.Regev.IR

/-!
# The extra IRs of the IND-CPA reduction

The reduction (`SigabaNeoStd.Examples.Regev.Reduction`) runs the adversary's graph inside its own:
it reads the adversary's queries and writes its answers exactly as `Program.wordOf` and
`Program.wordIn` do, and keeps the lazily sampled table of the random oracle in its own buffers,
scanned slot by slot by `loop` nodes. These IRs, besides those of
`SigabaNeoStd.Examples.Regev.IR`, do the work of one step. All follow the conventions of that file
and are total (`require` is `true`); none has random bits. Bits are elements of width `1`.

| IR | params | inputs | outputs |
| --- | --- | --- | --- |
| `QueryRead` | `c w h v L W` | `x : c × w`, `l : h × v` | `y : L × 1`, `k : 1 × W`: `PortRead` with a length region of width `v` |
| `FillChunks` | `c w L W` | `y : L × 1`, `k : 1 × W` | `x : c × 0`, the first region of `wordIn` |
| `LenRegion` | `c w W` | `k : 1 × W` | `x : c × 0`, `[k mod 2^w, 0, …, 0]` |
| `Lt` | `W` | `a, b : 1 × W` | `[a < b]` |
| `EqW` | `W` | `a, b : 1 × W` | `[a = b]` |
| `KeyEq` | `L W` | `q : L × 1`, `k : 1 × W`, `key : L × 1`, `len : 1 × W` | `[k = len ∧ q, key agree on the first k bits]` |
| `And`, `Or`, `AndNot` | — | `a, b : 1 × 1` | `[a ∧ b]`, `[a ∨ b]`, `[a ∧ ¬b]` |
| `Mux` | `n w` | `c : 1 × 1`, `a, b : n × w` | `a` if `c ≠ 0`, else `b` |
| `Inc` | `W` | `a : 1 × W` | `[(a + 1) mod 2^W]` |

**Width-0 outputs.** The output ports of `FillChunks` and `LenRegion` have width `0`: the machine's output word is empty
(`IR.outputStore` writes `0` bits per element), so an implementation does not spend steps on
elements the graph receives. The graph writes the elements of the meaning, which may be wide; the
buffer they go to checks its own width (`writeRef`). This is how the reduction writes a region of
the adversary's input port whose size the adversary never pays for.
-/

namespace SigabaNeo.Examples.Regev

open SigabaNeo.Graph

/-- `FillChunks⟨c, w, L, W⟩`: the first region of `Program.wordIn` for a region of `c` elements of
`w` bits, from the first `k` of `L` bits; the output port has width `0`. -/
def FillChunks : IR where
  name := "FillChunks"
  params := ["c", "w", "L", "W"]
  inputs := [pt "y" "L" 1, pt "k" 1 "W"]
  outputs := [pt "x" "c" 0]
  meaning ps xs _ :=
    let c := par ps 0; let w := par ps 1; let L := par ps 2
    [chunks c w ((natsToBits (fit L (port xs 0))).take (elem xs 1))]

/-- `LenRegion⟨c, w, W⟩`: a further region of `Program.wordIn` for a region of `c` elements of `w`
bits holding the length `k`: `k mod 2^w`, then zeros; the output port has width `0`. -/
def LenRegion : IR where
  name := "LenRegion"
  params := ["c", "w", "W"]
  inputs := [pt "k" 1 "W"]
  outputs := [pt "x" "c" 0]
  meaning ps xs _ :=
    let c := par ps 0; let w := par ps 1
    [(List.range c).map fun i => if i = 0 then elem xs 0 % 2 ^ w else 0]

/-- `QueryRead⟨c, w, h, v, L, W⟩`: the bit string of a region of `c` elements of `w` bits, cut at
the length `l` (the first element of a region of `h` elements of `v` bits) when `h ≠ 0`; as `L`
bits (cut and padded with zeros) and its length modulo `2^W`. This is `Program.wordOf` on the
first two regions of a word port. -/
def QueryRead : IR where
  name := "QueryRead"
  params := ["c", "w", "h", "v", "L", "W"]
  inputs := [pt "x" "c" "w", pt "l" "h" "v"]
  outputs := [pt "y" "L" 1, pt "k" 1 "W"]
  meaning ps xs _ :=
    let c := par ps 0; let w := par ps 1; let h := par ps 2; let L := par ps 4; let W := par ps 5
    let bs := portWord w h (fit c (port xs 0)) (elem xs 1)
    [fit L (bitsToNats bs), [bs.length % 2 ^ W]]

/-- `Lt⟨W⟩`: whether `a < b`. -/
def Lt : IR where
  name := "Lt"
  params := ["W"]
  inputs := [pt "a" 1 "W", pt "b" 1 "W"]
  outputs := [pt "c" 1 1]
  meaning _ xs _ := [[(decide (elem xs 0 < elem xs 1)).toNat]]

/-- `EqW⟨W⟩`: whether `a = b`. -/
def EqW : IR where
  name := "EqW"
  params := ["W"]
  inputs := [pt "a" 1 "W", pt "b" 1 "W"]
  outputs := [pt "c" 1 1]
  meaning _ xs _ := [[(decide (elem xs 0 = elem xs 1)).toNat]]

/-- `KeyEq⟨L, W⟩`: whether the bit strings `(q, k)` and `(key, len)` are equal: the same length,
and the same first `k` of their `L` bits. -/
def KeyEq : IR where
  name := "KeyEq"
  params := ["L", "W"]
  inputs := [pt "q" "L" 1, pt "k" 1 "W", pt "key" "L" 1, pt "len" 1 "W"]
  outputs := [pt "c" 1 1]
  meaning ps xs _ :=
    let L := par ps 0
    [[(decide (elem xs 1 = elem xs 3) &&
      queryWord L (port xs 0) (elem xs 1) == queryWord L (port xs 2) (elem xs 3)).toNat]]

/-- `And`: `a ∧ b` on bits. -/
def And : IR where
  name := "And"
  params := []
  inputs := [pt "a" 1 1, pt "b" 1 1]
  outputs := [pt "c" 1 1]
  meaning _ xs _ := [[(elem xs 0 != 0 && elem xs 1 != 0).toNat]]

/-- `Or`: `a ∨ b` on bits. -/
def Or : IR where
  name := "Or"
  params := []
  inputs := [pt "a" 1 1, pt "b" 1 1]
  outputs := [pt "c" 1 1]
  meaning _ xs _ := [[(elem xs 0 != 0 || elem xs 1 != 0).toNat]]

/-- `AndNot`: `a ∧ ¬b` on bits. -/
def AndNot : IR where
  name := "AndNot"
  params := []
  inputs := [pt "a" 1 1, pt "b" 1 1]
  outputs := [pt "c" 1 1]
  meaning _ xs _ := [[(elem xs 0 != 0 && !(elem xs 1 != 0)).toNat]]

/-- `Mux⟨n, w⟩`: `a` if the bit `c` is set, else `b`. -/
def Mux : IR where
  name := "Mux"
  params := ["n", "w"]
  inputs := [pt "c" 1 1, pt "a" "n" "w", pt "b" "n" "w"]
  outputs := [pt "y" "n" "w"]
  meaning ps xs _ :=
    let n := par ps 0
    [if elem xs 0 != 0 then fit n (port xs 1) else fit n (port xs 2)]

/-- `Inc⟨W⟩`: `a + 1 mod 2^W`. -/
def Inc : IR where
  name := "Inc"
  params := ["W"]
  inputs := [pt "a" 1 "W"]
  outputs := [pt "b" 1 "W"]
  meaning ps xs _ := [[(elem xs 0 + 1) % 2 ^ par ps 0]]

end SigabaNeo.Examples.Regev
