import SigabaNeoHardware.X86.Elf

open SigabaNeo.Hardware SigabaNeo.Hardware.X86

/-- Check a real binutils ELF with an unused leading instruction, distinct
file and virtual offsets, RIP-relative data, and non-loadable metadata. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected an ELF64 file")
  let file ← IO.FS.readBinFile path
  let some p := decodeImage ⟨.x86_64, "kernel", file⟩ | throw (IO.userError "unrecognized ELF")
  unless p.entryOffset == 1 && p.textOffset == 0x2000 && p.rodataOffset == 0x3000 &&
         p.totalSize == 0x4000 && p.rodata == ⟨#[1,0]⟩ &&
         p.text == ⟨#[0xcc,0x0f,0xb6,5,0xf8,0x0f,0,0,0x41,0x89,1,0x31,0xc0,0xc3]⟩ do
    throw (IO.userError "GNU ld and model disagree about the loadable image")
