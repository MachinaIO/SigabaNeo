import VerifiedGate
import Lean.Util.CollectAxioms

open Lean

run_cmd do
  let env ← getEnv
  let entries ← (System.FilePath.mk "VerifiedGate").readDir
  let mut expected : Nat := 1
  for item in entries do
    unless item.path.extension == some "lean" do continue
    let some part := item.path.fileStem | throwError "invalid Lean module"
    let n := Name.str `VerifiedGate part
    unless env.header.moduleNames.contains n do throwError "not audited: {n}"
    expected := expected + 1
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if !(`VerifiedGate).isPrefixOf name then continue
    modules := modules + 1
    for c in data.constants do
      if let .axiomInfo _ := c then throwError "unexpected axiom {c.name}"
      if let .thmInfo _ := c then
        for dep in ← collectAxioms c.name do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
            throwError "{c.name} depends on {dep}"
        count := count + 1
  if modules != expected || count == 0 then
    throwError "partial gate audit: {count} theorems in {modules} of {expected} modules"
  IO.println s!"Checked {count} theorem constants across all {modules} VerifiedGate modules"
