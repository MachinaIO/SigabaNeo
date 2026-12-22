import Front.Prog
import Lean.Elab.Term
import Lean.Parser
open Lean Elab Term Lachesis Lachesis.Front

/-- Elaborate the actual Front decoder output as an ordinary kernel-checked Lean term.
The compiler/parser are used to produce the statement, never to prove it. -/
elab "kernel% " file:str name:str : term => do
  let path := (System.FilePath.mk (← getFileName)).parent.getD "." / file.getString
  let text ← IO.FS.readFile path
  let .ok d := decodeKernelText text (some name.getString)
    | throwError "PTX decode failed for {name}"
  unless d.sregs.isEmpty do throwError "unexpected special registers"
  let .ok term := Parser.runParserCategory (← getEnv) `term (reprStr d.body)
    | throwError "cannot elaborate decoded body"
  elabTerm term (some (← elabType (← `(List (Guard Reg × Instr Reg)))))
