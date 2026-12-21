import ExpLUT.Decode
open Lean Elab Term Lachesis Lachesis.Front

/-- Array probes read precisely one launch register, threadIdx.x. -/
elab "lane% " name:str : term => do
  let path := (System.FilePath.mk (← getFileName)).parent.getD "." / "../ptx/stage.ptx"
  let text ← IO.FS.readFile path
  let .ok d := decodeKernelText text (some name.getString)
    | throwError "PTX decode failed for {name}"
  unless d.sregs == [.tid .x] do throwError "unexpected special registers"
  let .ok term := Parser.runParserCategory (← getEnv) `term (reprStr d.body)
    | throwError "cannot elaborate decoded body"
  elabTerm term (some (← elabType (← `(List (Guard Reg × Instr Reg)))))
