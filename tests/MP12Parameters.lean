import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.KeyLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WorkLayout

open SigabaNeo.Lattices.GPU.Trapdoor

private def checkTower (line : String) : IO Unit := do
  let some [b, n, count, d, p, k, power, hi, lo, g, h, gap, s, tiles, key, perturb, online] :=
      ((line.splitOn " ").drop 1).mapM String.toNat?
    | throw (IO.userError "invalid CRT tower row")
  let w := count*d
  let norm := Geometric.normAt b (k-1)
  let bound := 1+4*n*n*136*w
  let warpWords := 24 * Geometric.stepWords (s/2) * 32 + 72
  unless k == Nat.clog b p && power == b^(k-1) && hi*2^64+lo == norm &&
      h > 0 && (p*h)^2*4 ≥ g^2*norm && (p*h)^2 < g^2*norm &&
      gap ≥ 36 && gap%2 == 0 && 2*bound < 2^gap && (gap == 36 || 2*bound ≥ 2^(gap-2)) &&
      s == g*2^(gap/2) && tiles == (w*n+255)/256 &&
      key == 136*n*(5*count+3*w) && perturb == ((136+w)*n+127)/128*warpWords+3 &&
      online == n*count*((576+8*d)*Geometric.stepWords (g/2)+72) do
    throw (IO.userError s!"CRT parameter mismatch in {line}")

private def checkParameters (line : String) : IO Unit := do
  let some (b :: w :: fields) := (line.splitOn " ").mapM String.toNat?
    | throw (IO.userError "invalid MP12 parameter row")
  let k := Nat.clog b 2013265921
  let expected := [k, 136+w, Decision.shift b, 2^Geometric.gLog b, 2*Geometric.whiteHalf b,
    Lifting.components b, Recovery.corrections b w, Geometric.stepWords (Geometric.whiteHalf b),
    Geometric.digitHalf b, Geometric.normAt b (k-1), b^(k-1), Geometric.liftHalf b (k-1),
    Geometric.columnWords b w, Compiled.WorkLayout.pitch b w / 1024, 4*w,
    Layout.keyWords w, Layout.perturbWords b w - 3, Layout.perturbWords b w, Layout.onlineWords b w,
    4*Compiled.KeyLayout.flagIndex w + 8 + 2*2050*8 + 4*(136+w)*1024,
    4*Compiled.WorkLayout.drawStatus w + 16 + 4*1024,
    8*Compiled.WorkLayout.coinIndex b w + 104, 8*(136+w)*1024+8]
  unless fields == expected do
    throw (IO.userError s!"parameter mismatch at {b}/{w}, got {fields}, expected {expected}")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a parameter file")
  let rows ← IO.FS.lines path
  if rows.isEmpty then throw (IO.userError "empty MP12 parameter file")
  for row in rows do
    if row.startsWith "tower " then checkTower row else checkParameters row
  IO.println s!"Matched {rows.size} runtime parameter records against Lean"
