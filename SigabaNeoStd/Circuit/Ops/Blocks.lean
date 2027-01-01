import SigabaNeoStd.Circuit.Ops

/-! # Block rotations, conditional masking and framed tuple fields -/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit

/-- `n` zeros. -/
def zeros (n : ℕ) : List ℕ := List.replicate n 0

/-- The exponent `j`, or `W − j` when `neg = 1`. -/
def expOf (W j neg : ℕ) : ℕ := if neg = 1 then W - j else j

/-- `RotBlocks⟨W, m, w, s, neg⟩`: the `W` blocks of `m` elements rotated, block `i` to block
`(i + e) mod W` with `e = s` (`neg = 0`) or `e = W − s` (`neg = 1`). -/
def RotBlocks : Component where
  name := "RotBlocks"
  params := ["W", "m", "w", "s", "neg"]
  inputs := [pt "x" (.mul "W" "m") "w"]
  outputs := [pt "y" (.mul "W" "m") "w"]
  meaning ps xs _ :=
    let W := par ps 0; let m := par ps 1; let w := par ps 2
    let e := expOf W (par ps 3) (par ps 4)
    let x := fit (W * m) (port xs 0)
    [(List.range W).flatMap fun i =>
      ((x.drop ((i + W - e % W) % W * m)).take m).map (· % 2 ^ w)]

/-- `Mask⟨n, w⟩`: `x` if `c ≠ 0`, else zeros. -/
def Mask : Component where
  name := "Mask"
  params := ["n", "w"]
  inputs := [pt "c" 1 1, pt "x" "n" "w"]
  outputs := [pt "y" "n" "w"]
  meaning ps xs _ :=
    let n := par ps 0; let w := par ps 1
    [if elem xs 0 = 0 then zeros n else (fit n (port xs 1)).map (· % 2 ^ w)]

/-- The framed word at the start of a bit string and the rest (`Turing.MultiTapeTM.frame`: `1 b`
per bit, then `0`); `none` if the string ends first. -/
def unframe? : List Bool → Option (List Bool × List Bool)
  | true :: b :: rest => (unframe? rest).map fun r => (b :: r.1, r.2)
  | false :: rest => some ([], rest)
  | _ => none

/-- The framed words of a bit string, with `fuel` rounds. -/
def parseTupleF : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, w@(_ :: _) => match unframe? w with
    | some r => (parseTupleF n r.2).map (r.1 :: ·)
    | none => none

/-- The words of a tuple `encodeTuple ws` (`none` if the string is not such a tuple). -/
def parseTuple (w : List Bool) : Option (List (List Bool)) := parseTupleF w.length w

/-- The field `j` of a word that is a tuple of `n` words, if its length is at most `M` (exactly
`M` when `x = 1`). -/
def field? (n j M x : ℕ) (w : List Bool) : Option (List Bool) :=
  match parseTuple w with
  | some fs =>
    if fs.length = n ∧ j < n ∧ (if x = 1 then (fs.getD j []).length = M else (fs.getD j []).length ≤ M)
    then some (fs.getD j []) else none
  | none => none

/-- `Field⟨L, Wl, n, j, M, x⟩`: for the word held in the first `l` of `L` bits, `field? n j M x`:
its bits (padded to `M`), its length (modulo `2^Wl`) and `ok = 1`; zeros if there is none. -/
def Field : Component where
  name := "Field"
  params := ["L", "Wl", "n", "j", "M", "x"]
  inputs := [pt "w" "L" 1, pt "l" 1 "Wl"]
  outputs := [pt "y" "M" 1, pt "k" 1 "Wl", pt "ok" 1 1]
  meaning ps xs _ :=
    let L := par ps 0; let Wl := par ps 1; let M := par ps 4
    let w := (natsToBits (fit L (port xs 0))).take (elem xs 1)
    match field? (par ps 2) (par ps 3) M (par ps 5) w with
    | some f => [fit M (bitsToNats f), [f.length % 2 ^ Wl], [1]]
    | none => [zeros M, [0], [0]]

end SigabaNeo.Circuit.Ops
