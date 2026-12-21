import ExpLUT.PEPipeline

/-! External certificate and differential checks, separate from proof checking. -/
open ExpLUT ExpLUT.Replay Lachesis Lachesis.Front

private def number (s : String) : IO Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw (IO.userError s!"Invalid number {s}")

private def selectName (names : Array String) (file label : String) : IO String := do
  let selected := names.filter fun name =>
    if label.startsWith "pe" then
      name.contains (if file.endsWith "4.plan" then "4ELi24EE" else "7ELi126EE") &&
        name.endsWith (label ++ "EEEvT_i")
    else name.contains label && (label == "RoundTile" ||
      name.contains (if file.endsWith "16.plan" then "ILm16E" else "ILm32768E"))
  unless selected.size == 1 do throw (IO.userError s!"Ambiguous {label}: {selected}")
  return selected[0]!

private def checkBytes (l : KLaunch) (m : Bytes) (p : Nat) (want : ByteArray) : IO Unit := do
  for i in [:want.size] do
    let some loc := l.allocLoc 1 (p+i) | throw (IO.userError "Output outside heap")
    let got := m[loc]?
    unless got == some want[i]!.toFin do
      throw (IO.userError s!"Missing or incorrect store {reprStr loc}, expected {want[i]!}, got {reprStr got}")

private def layout (heap : List Alloc) : IO Dense.Layout := do
  let [cfg,pk,ct,key,w,scratch,online,master,secret,left,phase] := heap.map Alloc.base
    | throw (IO.userError "Bad dense fixture")
  return ⟨heap,cfg,pk,ct,key,master,left,secret,w,scratch,0,online,phase,true,false,true⟩

private def test (names : Array String) (file : String) : IO Unit := do
  let mut allocs := []
  let mut m : Bytes := {}
  let mut l : KLaunch := { grid := (1,1,1), block := (1,1,1), dyn := 0, args := [], allocs := [] }
  for line in ← IO.FS.lines file do
    match line.splitOn " " with
    | ["alloc", start, size, path] =>
      let data ← if path == "-" then pure ByteArray.empty else IO.FS.readBinFile path
      let base ← number start
      let n ← number size
      unless data.size ≤ n && base + n ≤ B && allocs.all (fun (a : Alloc) =>
          a.base+a.size ≤ base || base+n ≤ a.base) do throw (IO.userError "Bad heap")
      let a : Alloc := ⟨base,n,fun i =>
        if path == "-" then none else some (data[i]?.getD 0).toFin⟩
      allocs := allocs ++ [a]
    | ["run", label, count, active, flag, path] =>
      let name ← selectName names file label
      let src ← IO.FS.readFile s!"generated/entries/{name}.ptx"
      let .ok d := decodeKernelText src (some name) | throw (IO.userError s!"Decode {name}")
      let n ← number count
      let a ← number active
      let ptr ← number flag
      let arg ← IO.FS.readBinFile path
      let x := arg.toList.foldr (fun b acc => b.toNat + 256*acc) 0
      let dim := if ptr == 0 then 32 else 64
      l := { grid := ((n+dim-1)/dim,1,1), block := (dim,1,1), dyn := 0, allocs,
             args := [x,n] ++ if ptr == 0 then [] else [ptr] }
      unless 0 < a && a ≤ n && n < 2^31 && d.params.length == l.args.length &&
          (d.params.zip l.args).all (fun (p,y) => y < 256^p.size) do
        throw (IO.userError s!"Invalid arguments for {name}")
      let lanes := if a == n then dim*l.grid.1 else a
      if label == "peDecode" then
        let shape : Shape := if file.endsWith "4.plan" then ⟨4,24,1⟩ else ⟨7,126,1⟩
        let p ← layout allocs
        let q := Dense.phase p shape m
        let width := 16*shape.limbs
        let mem := snapshot allocs m
        unless x == q.packed && rowsReady allocs m width q do
          throw (IO.userError "Incomplete producer bytes or wrong arguments")
        let some tail := DecodeTail.extract? (d.body.drop (if shape.limbs == 4 then 990 else 1711))
          | throw (IO.userError "Missing decoder tail")
        let table := fun off => word mem (address q.ring off)
        let arena : Arena := ⟨0,B,by simp⟩
        unless Dense.ready arena q width (Dense.anchor shape) (2*Dense.anchor shape+Dense.poly shape)
            mem tail table do throw (IO.userError "Failed decoder byte or canonicality check")
      let b : Batch := ⟨d,l.args,l.grid.1,dim,List.range lanes,4000000000⟩
      unless b.accepted allocs do throw (IO.userError s!"Launch admission failed for {name}")
      match Replay.schedule allocs [b] m with
      | .error (i,pc) => throw (IO.userError s!"{file} {label} lane {i} stopped at PC {pc}, {reprStr d.body[pc]?}")
      | .ok bytes => m := bytes
      IO.println s!"{file} replayed {label} ({a}/{n} active, {lanes-a} padded)"
      (← IO.getStdout).flush
    | ["down", path] =>
      let shape : Shape := if file.endsWith "4.plan" then ⟨4,24,1⟩ else ⟨7,126,1⟩
      let p ← layout allocs
      let expected ← IO.FS.readBinFile path
      unless expected.size == 128*shape.limbs do throw (IO.userError "Bad projection size")
      for i in [:16] do
        let some v := Dense.down p shape m p.pk i | throw (IO.userError "Setup projection failed")
        for t in [:shape.limbs] do
          for k in [:8] do
            unless expected[8*(16*t+i)+k]!.toFin == byteOf v[t]! k do
              throw (IO.userError "Setup projection mismatch")
    | ["complex", addr, stride, path] =>
      let p ← number addr
      let s ← number stride
      let data ← IO.FS.readBinFile path
      unless 48 ≤ s && 0 < data.size && data.size % 48 == 0 do
        throw (IO.userError "Bad complex layout")
      for i in [:data.size/48] do
        for off in [0,24] do
          let j := 48*i+off
          checkBytes l m (p+s*i+off) (data.extract j (j+18))
    | ["check", addr, path] => checkBytes l m (← number addr) (← IO.FS.readBinFile path)
    | ["flag", addr, "1"] => checkBytes l m (← number addr) ⟨#[1,0,0,0]⟩
    | ["flag", addr, "0"] =>
      let p ← number addr
      for i in [:4] do
        let some loc := l.allocLoc 1 (p+i) | throw (IO.userError "Flag outside heap")
        unless !m.contains loc do throw (IO.userError "Unexpected flag write")
    | _ => throw (IO.userError s!"Malformed replay plan: {line}")
  IO.println s!"{file} passed byte comparisons"

def main (files : List String) : IO Unit := do
  let names ← IO.FS.lines "generated/entries/names"
  for file in files do test names file
