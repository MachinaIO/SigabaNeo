import SigabaNeo.Trusted.Circuit.Component

/-!
# Word Components

Components on words of `w` bits modulo `q`, for implementations of lattice schemes. The word length is a
parameter, so a scheme chooses `w = Θ(log κ)`. Operands are residues (`< q`), so additions and
subtractions need one conditional correction and no division.

| Component | precondition | outputs |
| --- | --- | --- |
| `AddMod_w(a, b, q)` | `0 < q`, `a, b < q` | `(a + b) mod q` |
| `SubMod_w(a, b, q)` | `0 < q`, `a, b < q` | `(a - b) mod q` |
| `MulMod_w(a, b, q)` | `0 < q`, `a, b < q` | `a b mod q` |
| `MulAddMod_w(c, a, b, q)` | `0 < q`, `a, b, c < q` | `(c + a b) mod q` |
| `ButterflyGS_w(a, b, t, q)` | `0 < q`, `a, b, t < q` | `(a + b) mod q`, `(a - b) t mod q` |
| `ButterflyCT_w(a, b, t, q)` | `0 < q`, `a, b, t < q` | `(a + b t) mod q`, `(a - b t) mod q` |
-/

namespace SigabaNeo.Circuit.Word

/-- The element of the scalar port `i`. -/
def arg (xs : List (List ℕ)) (i : ℕ) : ℕ := (xs.getD i []).headD 0

/-- A port of one `w`-bit word. -/
def port (x : String) : Port := { name := x, width := "w" }

/-- A Component on scalar `w`-bit residues: the last input is the modulus `q`, every other input is a
residue, and `f` gives the outputs from the inputs. -/
def residueComponent (name : String) (ins outs : List String) (f : List ℕ → List ℕ) : Component where
  name := name
  params := ["w"]
  inputs := ins.map port
  outputs := outs.map port
  require := fun _ xs =>
    let q := arg xs (ins.length - 1)
    decide (0 < q) && (List.range (ins.length - 1)).all fun i => decide (arg xs i < q)
  meaning := fun _ xs _ => (f ((List.range ins.length).map (arg xs))).map ([·])

def AddMod : Component := residueComponent "AddMod" ["a", "b", "q"] ["r"] fun
  | [a, b, q] => [(a + b) % q]
  | _ => [0]

def SubMod : Component := residueComponent "SubMod" ["a", "b", "q"] ["r"] fun
  | [a, b, q] => [(a + q - b) % q]
  | _ => [0]

def MulMod : Component := residueComponent "MulMod" ["a", "b", "q"] ["r"] fun
  | [a, b, q] => [a * b % q]
  | _ => [0]

def MulAddMod : Component := residueComponent "MulAddMod" ["c", "a", "b", "q"] ["r"] fun
  | [c, a, b, q] => [(c + a * b) % q]
  | _ => [0]

def ButterflyGS : Component := residueComponent "ButterflyGS" ["a", "b", "t", "q"] ["u", "v"] fun
  | [a, b, t, q] => [(a + b) % q, (a + q - b) * t % q]
  | _ => [0, 0]

def ButterflyCT : Component := residueComponent "ButterflyCT" ["a", "b", "t", "q"] ["u", "v"] fun
  | [a, b, t, q] => [(a + b * t) % q, (a + q - b * t % q) % q]
  | _ => [0, 0]

end SigabaNeo.Circuit.Word
