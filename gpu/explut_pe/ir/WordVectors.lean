import PE.ExpLUT.Practical.IR.Panel

/-! Print all significant words, including intermediate failed matrices.
The host and CUDA executables generate their own inputs and results. -/

open ExpLUT.LDL

private def showQ (x : Q) :=
  s!"{x.h.val} {x.l.val} {x.neg.toNat} {x.bad.toNat}"

private def showC (z : C) := s!"{showQ z.re} {showQ z.im}"

private def raw (h : Nat) (l : Nat := 0) (s : Bool := false) (b : Bool := false) :=
  Q.raw (h*radix+l) s b

private def words : List Q := [
  zero,raw 0 1,raw 0 1 true,one,raw 1 0 true,raw 0 (radix-1),
  raw 122 39185 true,raw 91 879867,raw 0 0 false true,raw (radix-1) (radix-1),
  raw (radix-1) (radix-1) true,raw 123 9 true true]

private def draw (id a : Nat) : Int :=
  if id = 20 ∧ a = 3 then -(2^63)
  else (↑((a*a*17 + a*43 + (a/7)*19 + 5*id + 2) % 9) : Int) - 4

private def args (id : Nat) : Parameters :=
  let cols := if id%2 = 0 then 12 else 21
  let s := if id = 16 then raw 5 else if id = 17 then zero
    else if id = 18 then raw (2^26) else if id = 19 then raw 200
    else raw 1048576 811287
  let r := if id = 16 then raw 3 else raw 1 1109
  let g := if id = 16 then raw 4 else if id = 18 then raw (2^24)
    else raw 32 109173
  ⟨4,cols,16,3,s,r,g,draw id⟩

private def vector (id : Nat) : IO Unit := do
  let p := args id
  match value p.setup with
  | none =>
    unless decide (id ≥ 16 ∧ id ≤ 18) do throw (IO.userError s!"unexpected init failure {id}")
    IO.println s!"slot {id} reject"
  | some c =>
    let (t,s) := value ((p.slot c (id%16)).program (fun _ => czero))
    unless s.ok == decide (id < 16) do throw (IO.userError s!"unexpected factor status {id}")
    IO.println s!"slot {id} {s.ok.toNat}"
    for q in [c.scale.diagonal,c.scale.alpha,c.scale.bottom,c.scale.cross] do
      IO.println (showQ q)
    for i in [:2*p.length] do IO.println (showC (c.roots i))
    for i in [:p.rows*p.cols] do IO.println (showC (t i))
    for i in [:p.rows*p.rows] do IO.println (showC (s.matrix i))

private def whiteInput (id a : Nat) : Int :=
  (↑((a*a*23+41*a+id*5) % 73) - (36:Int)) * 2^47 + ↑(97*a)

private def poison (u : Output) (id : Nat) : Output :=
  if id = 2 then
    let x := (u.bank 2).2
    let t := x.matrix 4
    let y := { x with matrix := put x.matrix 4 { t with re := { t.re with bad := true } } }
    { u with bank := fun i => if i = 2 then ((u.bank 2).1,y) else u.bank i }
  else if id = 3 then
    let b := { u.data.scale.bottom with bad := true }
    { u with data := { u.data with scale := { u.data.scale with bottom := b } } }
  else u

private def direct (id : Nat) : IO Unit := do
  let p := args (id%2)
  let some u := value (p.batch (fun _ _ => czero))
    | throw (IO.userError "batch unexpectedly failed")
  let s := p.online (poison u id) (whiteInput id)
  let w := value s.white
  let a := value s.applyAll
  let cs := value s.centers
  unless a.ok == decide (id < 2) && a.ok == cs.isSome do
    throw (IO.userError s!"unexpected draw status {id}")
  IO.println s!"draw {id} {cs.isSome.toNat}"
  for k in [:s.width*s.length] do IO.println (showC (w k))
  for k in [:s.width*s.length] do IO.println (showC (a.matrix k))
  if let some f := cs then
    for k in [:s.width*s.length] do IO.println (showQ (f k))

def main (_ : List String) : IO Unit := do
  for x in words do
    for y in words do
      for op in [Op.plus,.minus,.times,.divide,.root] do
        IO.println (showQ (computeQ op x y))
  for i in [:21] do vector i
  for i in [:4] do direct i
