-- Executable byte-level reference for the CLI differential fixtures.
def deterministic (count : Nat) : List UInt8 := List.replicate count 1

def replay (tape : List UInt8) : List UInt8 := tape.map (fun b ↦ b ^^^ 0x5a)

def main : IO Unit := do
  IO.println (deterministic 3)
  IO.println (replay [0, 1, 255])

