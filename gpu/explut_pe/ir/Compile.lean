import PE.ExpLUT.Practical.IR.Source

/-! Link the supplied text against the eight certified layouts.
Evaluation of an individual output file is lazy. The gate expansions
are theoretical sizes. This check does not materialize them. -/
open AdvancedEncryption.ExpLUT.Practical
open AdvancedEncryption.ExpLUT.Practical.FinitePE
open AdvancedEncryption.ExpLUT.Practical.Correctness
open ExpLUTSaved.Uniform

def targets : List (String × (String → Option (Listing.Files × Listing.Files))) :=
  [("small", fun text => IR.fromText small_fits smallInitialized Tables.small_ok (.plain) text),
   ("smallNoisy", fun text => IR.fromText noisy_fits noisyInitialized Tables.noisy_ok (.plain) text),
   ("calendar", fun text => IR.fromText calendar_fits calendarInitialized Tables.calendar_ok (.plain) text),
   ("small23", fun text => IR.fromText small_fits smallInitialized Tables.small_ok (.retry Extension.short 23) text),
   ("noisy23", fun text => IR.fromText noisy_fits noisyInitialized Tables.noisy_ok (.retry Extension.short 23) text),
   ("calendarFive", fun text => IR.fromText calendar_fits calendarInitialized Tables.calendar_ok (.indexed Extension.long 4) text),
   ("calendar23", fun text => IR.fromText calendar_fits calendarInitialized Tables.calendar_ok (.retry Extension.long 23) text),
   ("calendar64", fun text => IR.fromText calendar_fits calendarInitialized Tables.calendar_ok (.retry Extension.long 64) text)]

def main (args : List String) : IO Unit := do
  let [name] := args | throw (IO.userError "usage: Compile.lean FILE")
  let src ← IO.FS.readFile name
  for (label,compile) in targets do
    unless (compile src).isSome do throw (IO.userError s!"cannot link {label}")
    let other := src.replace "decode ref 0" "decode ref 0\ndecode ref 1"
    unless (compile other).isNone do throw (IO.userError s!"accepted unsupported graph for {label}")
    unless (compile (src ++ "return ref 0")).isNone do throw (IO.userError s!"ignored trailer in {label}")
    IO.println s!"Linked {label} to generator requests and lazy file emitters"
