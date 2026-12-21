import PE.ExpLUT.Practical.Source.ExactCap.Profiles

/-! Executable cross-checks. These assertions are outside the proofs. -/
open AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Source.ExactCap

private def require (label : String) (ok : Bool) : IO Unit := do
  if !ok then throw (IO.userError s!"Failed {label}")

private def testBlock (d e : ℚ) (z : Pair) : Square 2 :=
  fun i j => if i = j then (if i = 0 then d else e,0)
    else if i = 0 then z else qc z

private def two (d e : ℚ) (z : Pair) : Bool :=
  decide (0 ≤ d ∧ 0 ≤ e ∧ z.1^2+z.2^2 ≤ d*e)

private def rootsOK (w : Pair) (n : ℕ) : Bool :=
  let R := table w n
  decide (∀ j i : Fin n, root R j i = qr w n j.val i.val)

def main : IO Unit := do
  let mut total := 0
  for x in ([-2,-1/3,0,1/3,1,2,5] : List ℚ) do
    for y in ([-1,0,1,3,5] : List ℚ) do
      for z in ([(0,0),(1,0),(0,-1),(1/3,2/3),(-4,3),(5,0)] : List Pair) do
        require "Hermitian two-by-two" (check 2 (testBlock x y z) == two x y z)
        total := total+1
  require "empty matrix" (check 0 0)
  require "zero pivot followed by negative" (!check 2 (testBlock 0 (-1) 0))
  require "all small roots" (rootsOK smallW 16)
  let q : Raw 16 2 3 := fun a k i => ((a.val+3*k.val+7*i.val)%21:ℕ) - (10:ℤ)
  require "all small signed projections"
    (decide (∀ j i l, entries (words smallW 16) q j i l = qview smallW q j i l))
  require "boundary" (test smallW 340 (fun _ _ _ => 340 : Raw 1 1 1))
  require "above" (!test smallW 340 (fun _ _ _ => 341 : Raw 1 1 1))
  require "zero trap" (smallTest 0)
  require "constant trap" (!smallTest fun _ _ _ => 24)
  IO.println s!"Exact admission passed {total} two-by-two decisions, both pivot edge cases, all small roots and signed projections, both scalar caps and two full small inputs."
