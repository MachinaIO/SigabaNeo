import SigabaNeoStd.Lattices.GPU.Trapdoor.Parameters

/-! Compare all words of the runtime kernel arguments with the C++ objects. -/

open SigabaNeo.Lattices.GPU.Trapdoor

private def checkParameters (line : String) : IO Unit := do
  let some (b :: n :: d :: count :: r :: a :: m :: radius :: ta :: tt ::
      attempts :: rounds :: white :: wt :: trials :: gt :: data) := (line.splitOn " ").mapM String.toNat?
    | throw (IO.userError "invalid MP12 parameter row")
  unless 0 < count && count ≤ 64 && data.length == 35+12*count &&
      b ≥ 2 && b < 2^32 && n > 0 && d > 0 && d ≤ 64 do
    throw (IO.userError "invalid or truncated MP12 argument record")
  let basis := (List.range count).map fun i ↦
    Modulus.mk (data.getD (2*i) 0) (data.getD (2*i+1) 0)
  let s : Shape := ⟨b,n,d,basis,r,a,⟨m,radius,ta,tt,attempts,rounds,white,wt,trials,gt⟩⟩
  let mut rest := data.drop (2*count)
  let check := fun (field : String) (expected actual : ℕ) ↦ do
    unless actual == expected do
      throw (IO.userError s!"{field} mismatch at radix {b}, N={n}, digits={d}, basis={repr basis}")
  check "shape" s.packed (pack 64 (rest.take 20))
  rest := rest.drop 20
  for t in [s.lower, s.upper] do
    check "scratch" (t.packed n) (pack 64 (rest.take 5))
    rest := rest.drop 5
  for (t,i) in basis.zipIdx do
    check "tower" (s.tower i t) (pack 64 (rest.take 10))
    rest := rest.drop 10
    let h := s.liftHalf t
    unless s.length t ≤ d && s.power t < t.p && t.p ≤ s.power t*b &&
        h > 0 && (t.p*h)^2*4 ≥ s.g^2*s.norm t && (t.p*h)^2 < s.g^2*s.norm t do
      throw (IO.userError s!"invalid lift parameters for {b}/{t.p}")
  unless rest == [s.keyBytes,s.drawBytes,s.workBytes,s.outBytes,s.targetBytes] &&
      s.gap ≥ 36 && s.gap%2 == 0 && s.gap ≤ 64 && s.scale ≤ 37 &&
      (s.gap == s.gapCap || 2*s.gramBound < 2^s.gap) &&
      (s.gap == 36 || 2*s.gramBound ≥ 2^(s.gap-2)) do
    throw (IO.userError s!"allocation or precision mismatch at {b}/{n}/{d}")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a parameter file")
  let rows ← IO.FS.lines path
  if rows.isEmpty then throw (IO.userError "empty MP12 parameter file")
  for row in rows do checkParameters row
  IO.println s!"Matched {rows.size} runtime argument sets against Lean"
