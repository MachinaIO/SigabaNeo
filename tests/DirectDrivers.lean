import SigabaNeoStd.Lattices.PKE.Regev.DirectDrivers

namespace SigabaNeo.Tests.DriverRuns
open SigabaNeo.Circuit Direct SigabaNeo.Lattices.PKE.Regev
open SigabaNeo.Lattices.PKE.Regev.Math (dim width rows noise)

def check (name : String) (d : Driver) (h : List (List Bool)) (event : Event 2) : IO Unit := do
  let bs := encodeTuple h
  let a := bs.toArray
  let out := (d.logic bs.length).evaluate (fun j => a[j]?.getD false)
  let code := eventCode event
  unless code < 2^(d.width bs.length+1) do throw <| IO.userError s!"{name} width"
  for i in [:d.width bs.length+1] do
    unless out.read i == code.testBit i do throw <| IO.userError s!"{name} bit {i}"

def seqBits (n j : Nat) : List Bool := (List.range n).map fun i => ((i*17+j)%31 < 15 : Bool)

def answers (flip : Bool) (x : List Bool) := x.map fun b => [b ^^ flip]

def checkRegev (k : Nat) (x y : List Bool) (flip : Bool) : IO Unit := do
  let r := seqBits (rows k) 2
  let seed := seqBits k 1
  let s := seqBits (dim k*width k) 5
  let e := seqBits (rows k * (noise k + noise k)) 12
  let a := [x] ++ answers flip seed
  let b := a ++ [y] ++ answers flip s
  let c := [x,y] ++ answers flip r
  let d := b ++ answers flip e
  check "enc query" (encDriver flip k) [x] (.inr (.inr (0,seedAt k x)))
  check "enc coins" (encDriver flip k) [x,y] (.inr (.inl 1))
  check "enc out" (encDriver flip k) c (.inl (encOutput k x y r))
  check "key query" (keyDriver flip k) a (.inr (.inr (0,seed)))
  check "key coins" (keyDriver flip k) b (.inr (.inl 1))
  check "key out" (keyDriver flip k) d (.inl (keyOutput k seed y s e))

-- Exercise the public short-input branch and a nonzero seed without
-- allocating a full key generation circuit at a large index.
def small : IO Unit := do
  let x := [false,true,false]
  let seed := [true,false,true,true,false]
  for flip in [false,true] do
    check "seed suffix" (keyRequest flip 5) ([x] ++ answers flip seed) (.inr (.inr (0,seed)))
    check "initial sample" (keyDriver flip 5) [[]] (.inr (.inl 1))
    check "initial query" (encDriver flip 5) [[]] (.inr (.inr (0,List.replicate 5 false)))
    check "first reply" (encDriver flip 0) [x,[]] (.inr (.inl 1))
    let r := seqBits (rows 0) 2
    check "encrypted word" (encDriver flip 0) ([x,[]] ++ answers flip r)
      (.inl (encOutput 0 x [] r))

#eval small
end SigabaNeo.Tests.DriverRuns

-- The complete comparisons use many more gates. Run them with
-- lake env lean --run tests/DirectDrivers.lean
open SigabaNeo.Tests.DriverRuns in
def main : IO Unit := do
  checkRegev 0 [] [] false
  checkRegev 0 (seqBits 49 11) (seqBits 62 3) true
