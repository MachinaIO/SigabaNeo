import Std

/-!
Check every successful reply recorded by the device tests. The public row
is already in bit-reversed evaluation order. Transform the signed reply
and target independently by a decimation-in-frequency NTT over each prime.
This is a numerical regression test, separate from the proof certificates.
-/

private def word (b : ByteArray) (i : Nat) : Nat := Id.run do
  let mut w : UInt64 := 0
  for j in [0:8] do
    w := (w <<< 8) ||| b[8*i+7-j]!.toUInt64
  return w.toNat

private def ntt (p : Nat) (powers : Array Nat) (data : ByteArray) (off : Nat)
    (signed : Bool) : Array Nat := Id.run do
  let n := powers.size
  let mut a := Array.emptyWithCapacity n
  for i in [0:n] do
    let w := word data (off+i)
    let v := if signed && w ≥ 2^63 then (p - (2^64-w)%p)%p else w%p
    a := a.push (v*powers[i]!%p)
  for k in [0:n.log2] do
    let half := n >>> (k+1)
    for j in [0:n/2] do
      let r := j%half
      let i := 2*(j-r)+r
      let x := a[i]!
      let y := a[i+half]!
      a := a.set! i ((x+y)%p)
      a := a.set! (i+half) ((x+p-y)*powers[r <<< (k+1)]!%p)
  return a

private def checkTower (data : ByteArray) (n cols count i p root key target reply : Nat) :
    IO Unit := do
  unless 2 < p && p < 2^64 && 0 < root && root < p do
    throw (IO.userError "invalid modulus or root")
  let mut powers := Array.emptyWithCapacity n
  let mut w := 1
  for _ in [0:n] do
    powers := powers.push w
    w := w*root%p
  unless w == p-1 do throw (IO.userError "invalid root order")
  let mut sum := Array.replicate n 0
  for j in [0:cols] do
    let x := ntt p powers data (reply+j*n) true
    for k in [0:n] do
      let a := word data (key+(count*j+i)*n+k)
      unless a < p do throw (IO.userError s!"unreduced public row in tower {i}")
      let v := (sum[k]!+a*x[k]!)%p
      sum := sum.set! k v
  let u := ntt p powers data (target+i*n) false
  for k in [0:n] do
    unless word data (target+i*n+k) < p && u[k]! == sum[k]! do
      throw (IO.userError s!"device reply mismatch in tower {i}, evaluation {k}")

def main (args : List String) : IO Unit := do
  let path :: spec := args | throw (IO.userError "missing device results")
  let some (n :: cols :: count :: ns) := spec.mapM String.toNat?
    | throw (IO.userError "invalid device result descriptor")
  let replies := ns.drop (2*count)
  unless n > 0 && n == 2^n.log2 && cols > 0 && count > 0 && !replies.isEmpty &&
      replies.all (· > 0) do throw (IO.userError "empty or invalid device case")
  let data ← IO.FS.readBinFile path
  let expected := n*(replies.length*cols*count+replies.sum*(count+cols))
  unless data.size == 8*expected do
    throw (IO.userError s!"expected {8*expected} device bytes, found {data.size}")
  let mut off := 0
  for m in replies do
    let key := off
    off := off+n*cols*count
    for _ in [0:m] do
      for i in [0:count] do
        checkTower data n cols count i ns[2*i]! ns[2*i+1]! key off (off+n*count)
      off := off+n*(count+cols)
  IO.println s!"Matched {replies.sum} replies across all {count} towers (N={n}, columns={cols})"
