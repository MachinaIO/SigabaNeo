import ExpLUT.DenseChecked

/-! Standalone execution harness. No proof declarations.
Run from the verified project with the named full-replay images. -/
open ExpLUT ExpLUT.Replay Lachesis.Front

private structure Fixture where
  stem : String
  shape : Shape

private def selectFixture (name : String) : IO Fixture := do
  let two := name.startsWith "xor-"
  let profile := if two then (name.drop 4).toString else name
  let (l,r) ← match profile with
    | "legacy4" => pure (4,24)
    | "small7" | "noisy7" => pure (7,126)
    | _ => throw (IO.userError "expected [xor-]legacy4, [xor-]small7 or [xor-]noisy7")
  return ⟨"generated/full-replay/" ++ name, ⟨l,r,if two then 2 else 1⟩⟩

private def Fixture.plan (f : Fixture) (suffix : String) :=
  IO.FS.lines s!"{f.stem}-{suffix}{f.shape.limbs}.plan"

private def fixture (f : Fixture) (part : String) : IO Dense.Layout := do
  let setup ← f.plan part
  let first ← f.plan "first"
  let sample ← f.plan "sample"
  let mut h : List Alloc := []
  -- The two extra allocations are the empty branch buffer and immutable
  -- tape. In full or checked mode, only the Setup inputs are used.
  for line in (setup.extract 0 11).push first[11]! |>.push sample[12]! do
    let ["alloc",base,size,path] := line.splitOn " " | throw (IO.userError "alloc")
    let some b := base.toNat? | throw (IO.userError "base")
    let some n := size.toNat? | throw (IO.userError "size")
    let data ← if path == "-" then pure ByteArray.empty else IO.FS.readBinFile path
    unless data.size ≤ n && (h.length != 11 || data.size == 0) do throw (IO.userError "size mismatch")
    h := h ++ [⟨b,n,fun i => if path == "-" then none else some (data[i]?.getD 0).toFin⟩]
  let [cfg,pk,ct,key,w,scratch,online,master,secret,left,phase,branches,_] := h.map Alloc.base
    | throw (IO.userError "layout")
  unless heapOK h && Dense.readNat (snapshot h {}) key 4 == some f.shape.steps do
    throw (IO.userError "heap or program depth")
  return ⟨h,cfg,pk,ct,key,master,left,secret,w,scratch,branches,online,phase,true,false,true⟩

private def decode (name : String) : IO KDecoded := do
  let src ← IO.FS.readFile s!"generated/entries/{name}.ptx"
  let .ok d := decodeKernelText src (some name) | throw (IO.userError s!"decode {name}")
  return d

private def buildPlan (f : Fixture) (part : String) : IO Dense.Plan := do
  let shape := f.shape
  let layout ← fixture f part
  let setup ← decode (Dense.symbol shape .setup)
  let mut table : Dense.Kind → KDecoded := fun _ => setup
  for k in [Dense.Kind.switch,.digits,.mul,.product,.helper,.lut,.factor,.keyGen,.sample,.enc,
            .companion,.dec] do
    let d ← decode (Dense.symbol shape k)
    let prev := table
    table := fun j => if j = k then d else prev j
  return ⟨layout,table,4000000000⟩

private def check (h : List Alloc) (m : Bytes) (line : String) : IO Unit := do
  let ["check",addr,path] := line.splitOn " " | throw (IO.userError "check")
  let some a := addr.toNat? | throw (IO.userError "addr")
  let data ← IO.FS.readBinFile path
  unless data.size > 0 do throw (IO.userError "empty comparison")
  for i in [:data.size] do
    unless stored h m (a+i) == some data[i]!.toFin do throw (IO.userError s!"mismatch {a+i}")
  IO.println s!"matched {data.size} stored bytes at {a}"

private def controls : IO Unit := do
  let h : List Alloc := [⟨65536,32,fun _ => none⟩]
  let out : List PEArray := [⟨65536,8,4,2⟩]
  let test := fun i => Dense.checkEvent h 32 i
    (fun _ j => Dense.ownsByte out 2 i (65536+j))
    (fun _ j => Dense.readsByte out 2 i (65536+j))
  let rd := fun xs => Lachesis.Ev.acc (L := Loc) ⟨xs,.read .weak .ret (.num 1)⟩
  let wr := fun xs => Lachesis.Ev.acc (L := Loc) ⟨xs,.write .weak 1⟩
  let mine := Loc.byte "tmp" (some (0,some 0)) 0
  let param := Loc.byte "p" none 0
  let prev := Loc.heap 0 3
  let next := Loc.heap 0 8
  unless test 0 (wr [mine,prev]) && test 0 (rd [mine,prev,param,.heap 0 4]) &&
      test 1 (wr [next]) && test 2 (rd [param]) do
    throw (IO.userError "valid private, parameter, slot or stride padding access rejected")
  for (i,e) in [(0,wr [prev,next]),(0,rd [prev,next]),(1,rd [prev]),(1,wr [mine]),
                (2,rd [next]),(0,wr [param]),(0,rd [.heap 0 32]),(0,wr [.heap 0 4])] do
    if test i e then throw (IO.userError "invalid footprint accepted")
  IO.println "footprint controls passed"

private def pilot (f : Fixture) (p : Dense.Plan) (instrument : Bool) : IO Unit := do
  let shape := f.shape
  let mut m : Bytes := {}
  let mut grids := 0
  for j in Dense.beforeDecode shape do
    let start ← IO.monoMsNow
    match j with
    | (st,.grid op count) =>
      let some (k,ws) := Dense.packet p.toLayout shape st m op | throw (IO.userError "packet")
      let b := Dense.batch p k ws count
      unless b.accepted p.heap && ws.all (· < B) do throw (IO.userError s!"rejected {k.label}")
      if grids == 3 then
        let e := b.env p.heap 0
        let out := Dense.targets p.toLayout shape st op count
        let accept := Dense.checkEvent p.heap 32 0
          (fun k j => Dense.ownsByte out count 0 (LachesisReplayLink.absAddr p.heap k j))
          (fun k j => Dense.readsByte out count 0 (LachesisReplayLink.absAddr p.heap k j))
        let some r := (if instrument then
            Checked.drive accept e (b.init p.heap) e.code.toArray b.fuel {pc := e.entry} m
          else (lane e (b.init p.heap) b.fuel m).toOption) | throw (IO.userError "lane")
        IO.println s!"pilot only {k.label} first lane {r.bytes.size} keys {(← IO.monoMsNow)-start} ms"
        return
      let some n := (if instrument then Checked.job else Dense.stepJob) p shape m j | throw (IO.userError s!"failed {k.label}")
      m := n
      IO.println s!"pilot {k.label} {count} active {b.order.length} physical {m.size} keys {(← IO.monoMsNow)-start} ms"
      if grids == 0 then check p.heap m (← f.plan "setup")[12]!
      if grids == 1 then check p.heap m (← f.plan "first")[13]!
      if grids == 2 then check p.heap m (← f.plan "first")[15]!
      (← IO.getStdout).flush
      grids := grids + 1
    | _ =>
      let some n := Dense.stepJob p shape m j | throw (IO.userError "host")
      m := n
  throw (IO.userError "pilot did not reach multiply")

-- These are isolated diagnostics. Only full and checked start at Setup and
-- reach the decoder without checkpoint inputs.
private def checkedSegment (f : Fixture) (p : Dense.Plan) (name : String) : IO Unit := do
  let shape := f.shape
  let tau := 3*shape.limbs
  let part := if name == "checked-sample" then "sample" else "enc"
  let lines ← f.plan part
  let mut m : Bytes := {}
  let jobs : List Dense.Job := if part == "sample" then
      [(.keyGen,.grid .factor 16),(.keyGen,.host .checkFactor),(.keyGen,.grid .keyGen 4),
       (.keyGen,.grid .sample 4),(.keyGen,.host .checkSample)]
    else [(.enc,.grid .enc (shape.rows+tau)),(.enc,.grid .companion (4*(2*tau)*tau*2))]
  for j in jobs do
    let some next := Checked.job p shape m j | throw (IO.userError s!"{part} job failed")
    m := next
    if let (st,.grid op _) := j then
      let some (k,_) := Dense.packet p.toLayout shape st m op | throw (IO.userError "packet")
      let indices : List Nat := match k with
        | .factor => [14]
        | .keyGen => [18,19,20,21]
        | .sample => [23,24,25]
        | .enc => [12]
        | .companion => [14]
        | _ => []
      unless !indices.isEmpty do throw (IO.userError "missing expected fields")
      IO.println s!"checkpoint {k.label} passed"
      for i in indices do check p.heap m lines[i]!
      (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  if args == ["controls"] then return ← controls
  let (mode,profile) ← match args with
    | [mode] => pure (mode,"legacy4")
    | [mode,profile] => pure (mode,profile)
    | _ => throw (IO.userError "select a prefix or diagnostic mode and an optional profile")
  let f ← selectFixture profile
  let shape := f.shape
  unless ["pilot","checked-pilot","full","checked","checked-tail","checked-enc","checked-sample"].contains mode do
    throw (IO.userError "unknown mode")
  let part := match mode with
    | "checked-tail" => "tail"
    | "checked-sample" => "sample"
    | "checked-enc" => "enc"
    | _ => "setup"
  let p ← buildPlan f part
  IO.println s!"{profile} depth={shape.steps} decoded all 13 prefix entries and loaded 13 allocations"
  (← IO.getStdout).flush
  if mode == "pilot" || mode == "checked-pilot" then return ← pilot f p (mode == "checked-pilot")
  if part == "enc" || part == "sample" then return ← checkedSegment f p mode
  let d ← decode s!"_ZN6explut2pe7executeINS0_2PEILi{shape.limbs}ELi{shape.rows}EE8peDecodeEEEvT_i"
  let (m,n) ← if mode == "checked" then do
      let some pair := Checked.run p shape d | throw (IO.userError "checked run failed")
      pure pair
    else do
      let some m := (if part == "tail" then Checked.job p shape {} (.dec,.grid .dec 4)
        else Dense.executePrefix p shape) | throw (IO.userError "prefix or tail failed")
      IO.println (if part == "tail" then "checkpoint peDec passed" else "executePrefix completed")
      (← IO.getStdout).flush
      let b := Checked.decoderBatch p shape m d
      unless b.accepted p.heap do throw (IO.userError "decoder admission")
      let some n := (if mode != "full" then Checked.decoder b p.heap m
        else (serial b p.heap b.order m).toOption) | throw (IO.userError "decoder")
      pure (m,n)
  let tail ← f.plan "tail"
  check p.heap m tail[12]!
  check p.heap n tail[14]!
  check p.heap n tail[15]!
  IO.println s!"{mode} producer and decoder matched"
