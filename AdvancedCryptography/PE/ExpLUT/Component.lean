import PE.GrowingBranchingProgram
import SigabaNeoStd.Circuit.Ops.Blocks

/-! # Canonical layer tables for growing branching programs -/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Ops
open AdvancedCryptography.PE.BranchingProgram

/-- The outputs of `TableParse` on a word `w`, for `S` states and `T` steps. -/
def tableParse (S b T : ℕ) (w : List Bool) : List (List ℕ) :=
  let bad := [[0], zeros (T * 2 ^ b), zeros T]
  if hS : 0 < S then
    match T with
    | 0 => bad
    | t + 1 =>
      let F := Growing.decodeLayerTable hS t w
      [[(decide (Growing.layerTableWord hS F = w)).toNat],
        (List.range (t + 1)).flatMap fun i =>
          (List.range (2 ^ b)).map fun u => Growing.tableEntry hS F i u % 2 ^ b,
        (List.range (t + 1)).map fun i => if i = t then 1 else 0]
  else bad

/-- `TableParse⟨S, b, T, M, Wl⟩`: for the word in the first `l` of `M` bits and `T = t + 1`
steps, whether it is the table word of a program of `S` states (`ok`), the tables
`tab_{i W + u} = L_i(u)` (`W = 2^b`, the next state for `i < t`, the output bit for `i = t`) and
the mode of each step (`1` at the last one). For `T = 0` or `S = 0`, `ok = 0`. -/
def TableParse : Component where
  name := "TableParse"
  params := ["S", "b", "T", "M", "Wl"]
  inputs := [pt "w" "M" 1, pt "l" 1 "Wl"]
  outputs := [pt "ok" 1 1, pt "tab" (.mul "T" (.pow2 "b")) "b", pt "mode" "T" 1]
  meaning ps xs _ :=
    let M := par ps 3
    tableParse (par ps 0) (par ps 1) (par ps 2) ((natsToBits (fit M (port xs 0))).take (elem xs 1))

end AdvancedCryptography.ExpLUT.Arch
