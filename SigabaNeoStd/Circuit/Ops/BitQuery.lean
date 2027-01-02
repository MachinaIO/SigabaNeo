import SigabaNeoStd.Circuit.Ops

/-! # A single left-or-right query on a pair of bits -/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit

/-- The left-or-right query `encodeTuple [[x], [y]]`: `1 x 0 1 y 0`. -/
def lrWord (x y : Bool) : List Bool := [true, x, false, true, y, false]

/-- The pair of bits a word encodes as a left-or-right query, if any. -/
def decodeLR (q : List Bool) : Option (Bool × Bool) :=
  match q with
  | [true, x, false, true, y, false] => some (x, y)
  | _ => none

/-- `DecodeLR⟨L, W⟩`: whether the query (the first `k` of `L` bits) is a left-or-right query
`(x, y)` while `used = 0`; then `μ = if b then y else x`; and the new `used`. -/
def DecodeLR : Component where
  name := "DecodeLR"
  params := ["L", "W"]
  inputs := [pt "q" "L" 1, pt "k" 1 "W", pt "used" 1 1, pt "b" 1 1]
  outputs := [pt "ok" 1 1, pt "mu" 1 1, pt "used'" 1 1]
  meaning ps xs _ :=
    let L := par ps 0
    let q := queryWord L (port xs 0) (elem xs 1)
    let used := elem xs 2 != 0; let b := elem xs 3 != 0
    match decodeLR q, used with
    | some (x, y), false => [[1], [(if b then y else x).toNat], [1]]
    | _, _ => [[0], [0], [used.toNat]]

attribute [local simp] Bool.toNat_le

theorem DecodeLR.shaped : DecodeLR.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [L, W], _ =>
    simp only [DecodeLR]
    split <;> simp [Component.Shaped, pt, Size.eval]

end SigabaNeo.Circuit.Ops
