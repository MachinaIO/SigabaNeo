import ExpLUT

open Lachesis Lachesis.Front ExpLUT

namespace Lachesis
deriving instance DecidableEq for Instr
end Lachesis

/-- Check the freshly parsed body even when Lake reused cached modules. -/
def check (file name : String) (size : Nat) (body : Option Code)
    (special : List PTX.SReg := []) (target : Option Nat := none) : IO Unit := do
  let text ← IO.FS.readFile ("ptx/" ++ file ++ ".ptx")
  match decodeKernelText text (some name) with
  | .error msg => throw (IO.userError s!"Rejected {name}: {msg}")
  | .ok d =>
    unless d.body.length == size && d.sregs == special do
      throw (IO.userError s!"Unexpected size or initial register map for {name}")
    if let some expected := body then
      let actual := if target.isSome then d.body.take expected.length else d.body
      unless decide (actual = expected) do throw (IO.userError s!"Body mismatch for {name}")
    if let some pc := target then
      unless decide (d.body[pc]? = some (none,.exit)) do
        throw (IO.userError s!"Missing exit for {name}")
    IO.println s!"Decoded {file}.ptx {name} ({size} lines)"

def main : IO Unit := do
  check "pe" "pe_mac" 21 (some macBody)
  check "pe" "pe_factor" 18 (some factorBody)
  check "dispatch" "_ZN6explut2pe7executeINS0_2PEILi4ELi24EE8peDecodeEEEvT_i"
    1291 (some (decodeHead 1289 36864 74752)) [.ntid .x,.ctaid .x,.tid .x] (some 1289)
  check "dispatch" "_ZN6explut2pe7executeINS0_2PEILi7ELi126EE8peDecodeEEEvT_i"
    2654 (some (decodeHead 2652 263424 528640)) [.ntid .x,.ctaid .x,.tid .x] (some 2652)
  check "pe" "pe_phase" 13 (some phaseBody)
  check "core" "shoup_mul" 16 (some shoupBody)
  check "core" "dif" 27 (some difBody)
  check "core" "dit" 27 (some ditBody)
  check "core" "aut" 25 (some autBody)
  check "core" "dc_step" 32 (some dcBody)
  check "probes" "limb_add" 15 (some addBody)
  check "probes" "limb_sub" 15 (some subBody)
  check "probes" "limb_mul" 26 (some mulBody)
  check "probes" "root_step" 11 (some rootBody)
  check "probes" "scaled_root" 165 none
  check "probes" "lookup" 46 (some lookupBody)
  check "preimage" "_Z11setupKernelPKN6explut3pre7SamplerILm4ELm3ELm2ELm2ELi2ELi8EE5InputEPNS2_7OfflineEPi"
    3849 (some setupHead) [.tid .x,.ctaid .x] (some 3847)
  check "preimage" "_Z14preimageKernelPKN6explut3pre7SamplerILm4ELm3ELm2ELm2ELi2ELi8EE5InputEPKNS2_7OfflineEPKmSA_mmPNS2_4DrawEPi"
    11324 (some sampleHead) [.ctaid .x,.ntid .x,.tid .x] (some 11322)
