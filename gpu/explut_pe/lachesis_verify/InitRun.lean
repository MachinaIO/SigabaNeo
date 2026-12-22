import ExpLUT.InitSchedule
import ExpLUT.InitShape
open Lachesis Lachesis.Front ExpLUT ExpLUT.InitPTX ExpLUT.InitPTX.Verify

def main (xs : List String) : IO Unit := do
  let mut failed := false
  for t in [InitPTX.Task.enc,.key,.setup,.companion] do
    for b in [false,true] do
      let a : Mode := ⟨t,b⟩
      if !xs.isEmpty && !xs.contains a.name then continue
      let src ← IO.FS.readFile ("generated/entries/" ++ a.name ++ ".ptx")
      let .ok d := decodeKernelText src (some a.name) | throw (IO.userError "decode failed")
      let cs := d.body.toArray
      unless audit a d && slices a d.body do
        failed := true
        IO.println s!"FAIL {a.name} ABI={audit a d} slices={slices a d.body}"
        for (pc,code) in cuts a do
          for (ins,j) in code.zipIdx do
            if cs[pc+j]? ≠ some ins then
              IO.println s!"slice {pc} first discrepancy {pc+j}: {reprStr cs[pc+j]?}"
              break
      let mut max := 0
      let mut cnt := 0
      let mut bad := false
      for i in List.range a.n do
        if bad then break
        for j in List.range (variants a) do
          let c := variant a i j
          match certify c cs (ceiling a) (start c) 0 [] with
          | .fail pc k =>
            IO.println s!"FAIL {a.name} i={i} j={j} pc={pc} used={k} at {reprStr cs[pc]?}"
            bad := true
            break
          | .pass k writes =>
            unless decide (k+(a.prologue.length+1) ≤ ceiling a) && writes.reverse == plan c do
              IO.println s!"FAIL {a.name} i={i} j={j} cost={k} writes={writes.length} expected={(plan c).length}"
              for ((u,v),idx) in (writes.reverse.zip (plan c)).zipIdx do
                if u != v then
                  IO.println s!"discrepancy at index {idx} got {reprStr u} expected {reprStr v}"
                  break
              bad := true
              break
            max := Nat.max max (k+(a.prologue.length+1))
            cnt := cnt+1
            if cnt%512 = 0 then
              IO.println s!"checked {cnt} {a.name}"
              (← IO.getStdout).flush
      failed := failed || bad
      if !bad then
        IO.println s!"SCHEDULE {a.name} body={cs.size} variants={variants a} count={cnt} maximum={max} ceiling={ceiling a} stores={a.writes.length}"
      (← IO.getStdout).flush
  if failed then throw (IO.userError "structural check failed")
  IO.println "PASS"
