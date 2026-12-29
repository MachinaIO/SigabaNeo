import PE.ExpLUT.Impl.TableStream

/-!
# The store at the start of the main phase of the `TableParse` machine

For `S > 0`, `T = t + 1`, the word `W` (length `M`) and the cut `l < 2^Wl`, the prelude `pre`
leaves the store `G (c0 …) (m0 …)`: the parameters, the input words and the templates of the
main phase (`c0`), the stream at position `0`, a zero table and a zero register (`m0`).
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTWords SigabaNeo.ComponentMachines.ExpLUTTable
open scoped Prog
open AdvancedCryptography.PE.BranchingProgram

namespace TableTM

/-- The address width `A`. -/
abbrev aw (S : ℕ) : ℕ := Growing.tableAddress S

/-- The words fixed through the main phase. -/
def c0 (S b T M Wl : ℕ) (W : List Bool) (l : ℕ) : Cs where
  p0 := Component.bitsBE (Nat.size S) S
  p1 := Component.bitsBE (Nat.size b) b
  p2 := Component.bitsBE (Nat.size T) T
  p3 := Component.bitsBE (Nat.size M) M
  p4 := Component.bitsBE (Nat.size Wl) Wl
  w := W
  l := Component.bitsBE Wl l
  uA1 := List.replicate (aw S + 1) true
  uA := List.replicate (aw S) true
  zA := List.replicate (aw S + 1) false
  oneA := List.replicate (aw S) false ++ [true]
  sq := Component.bitsBE (aw S + 1) S
  uC := List.replicate (256 * S) true
  uPC := List.replicate (2 ^ aw S - 256 * S) true
  u2b := List.replicate (2 ^ b) true
  ut := List.replicate (T - 1) true
  zb := List.replicate b false
  ub := List.replicate b true
  zw := List.replicate Wl false
  ow := (List.replicate Wl false ++ [true]).tail

/-- The words that change, at the start of the main phase. -/
def m0 (S b T Wl : ℕ) (W : List Bool) (l : ℕ) : MS where
  wc := W
  lc := Component.bitsBE Wl l
  e := false
  sh := false
  bad := false
  x1 := false
  x := []
  g1 := []
  g2 := []
  tab := List.replicate (T * 2 ^ b * b) false
  R := List.replicate (256 * S * (aw S + 1)) false
  cur := []
  v := []
  pw := []
  r := []
  cv := []
  E := []
  sc := []
  c1 := []
  c2 := []
  c3 := []
  c4 := []
  mode := []

/-- The rounds of the main phase: `T (P (A + 1) + 2^b (A + b + 1) + 1)`. -/
def Rm (S b T : ℕ) : ℕ := T * (2 ^ aw S * (aw S + 1) + 2 ^ b * (aw S + b + 1) + 1)

/-- The bound on the words: `M + Wl + T + T 2^b b + P A + 2^b + |S| + |b| + 1`. -/
def Bm (S b T M Wl : ℕ) : ℕ :=
  M + Wl + T + T * 2 ^ b * b + 2 ^ aw S * aw S + 2 ^ b + Nat.size S + Nat.size b + 1

/-- The main phase after the prelude. -/
def mainRest : Prog 48 := seqs layers [outLayer, fin]

theorem main_eq : main = pre ⨾ mainRest := rfl

end TableTM

end AdvancedCryptography.ExpLUT.Arch
