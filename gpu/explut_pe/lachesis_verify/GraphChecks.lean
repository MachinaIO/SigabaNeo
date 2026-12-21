import ExpLUT.DenseChecked

/-! External C++ layout comparison. The catalog and the numeric bodies are
checked separately. This file checks dispatch metadata only. -/
open ExpLUT ExpLUT.Dense Lachesis.Front

private def parse (s : String) : IO Nat := do
  let some x := s.toNat? | throw (IO.userError s!"Expected a number, got {s}")
  return x

def main (paths : List String) : IO Unit := do
  let withFields := paths.head? == some "--fields"
  let paths := if withFields then paths.drop 1 else paths
  let names ← IO.FS.lines "generated/entries/names"
  for path in paths do
    let lines ← IO.FS.lines path
    let [l,h,t,cfg,pk,ct,key,master,left,secret,sample,scratch,branches,online,result,factor,draw] ←
        (lines[0]!.splitOn " ").mapM parse | throw (IO.userError "Missing layout")
    let s : Shape := ⟨l,h,t⟩
    -- The first step reads bit zero and the second reads bit one.
    let a : Alloc := ⟨key,48,fun i => some (if i == 8 then 1 else 0)⟩
    let p : Layout := ⟨[a],cfg,pk,ct,key,master,left,secret,sample,scratch,branches,online,
                      result,true,false,true⟩
    unless status p s == factor && status p s + 16 == draw do
      throw (IO.userError s!"Status layout mismatch {path}")
    let fields ← if withFields then IO.FS.lines (path ++ ".fields") else pure #[]
    let mut fieldIndex := 0
    let mut index := 1
    let mut active := 0
    let mut physical := 0
    for (stage,action) in jobs s do
      if let .grid op n := action then
        let label :: count :: args := lines[index]!.splitOn " "
          | throw (IO.userError "Missing C++ launch")
        let (tag,ws) ← match op with
          | .decode => pure ("peDecode",[p.cfg,p.pk,p.ct,p.result])
          | _ => do
            let some (k,ws) := packet p s stage {} op
              | throw (IO.userError s!"Missing dispatch at {path} {index}")
            unless names.contains (symbol s k) do
              throw (IO.userError s!"Unlinked kernel {symbol s k}")
            pure (k.label,ws)
        unless label == tag && (← parse count) == n && (← args.mapM parse) == ws do
          throw (IO.userError s!"Argument mismatch {path} {index}, {tag} {n} {ws} versus {lines[index]!}")
        unless Checked.roomOK p s stage op n do throw (IO.userError s!"Output bounds {path} {tag}")
        if withFields then
          for a in targets p s stage op n do
            let some f := fields[fieldIndex]? | throw (IO.userError s!"Missing field {tag}")
            let want := [a.base,a.stride,a.width,a.count]
            unless (← (f.splitOn " ").mapM parse) == want do
              throw (IO.userError s!"Field {tag} {fieldIndex} expected {want}, got {f}")
            fieldIndex := fieldIndex + 1
        active := active+n
        physical := physical+((n+31)/32)*32
        index := index+1
    if withFields then
      unless fieldIndex == fields.size do throw (IO.userError s!"Extra fields for {path}")
      IO.println s!"Checked {fieldIndex} output field layouts"
    unless index == lines.size do throw (IO.userError s!"Extra launches for {path}")
    IO.println s!"Checked {path} ({index-1} grids, {active} active lanes, {physical-active} padded)"
