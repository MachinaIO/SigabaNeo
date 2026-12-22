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
    if ["aut","stage_mul","stage_dif","stage_dit","stage_aut","stage_dc"].contains name then
      let layout := if name == "aut" then autLayout else if name == "stage_mul" then mulLayout else
        if name == "stage_aut" then stageAutLayout else
        if name == "stage_dc" then stageDcLayout else butterLayout name
      unless reprStr d.V.vars == reprStr layout.vars && d.ext.isNone &&
          d.dirs.isEmpty && !d.peers && !d.paired && d.warned.unfused == 0 &&
          d.warned.uni == 0 && d.warned.guardedUni == 0 do
        throw (IO.userError s!"Unexpected launch layout for {name}")
    if file == "preimage" && size == 11324 then
      unless reprStr d.V.vars == reprStr sampleLayout.vars do
        throw (IO.userError "Unexpected sample variable layout")
    if file == "preimage" && size == 3849 then
      unless decide (d.body.drop 3844 = setupStatusTail) do
        throw (IO.userError "Unexpected setup status path")
    if let some expected := body then
      let actual := if target.isSome then d.body.take expected.length else d.body
      unless decide (actual = expected) do throw (IO.userError s!"Body mismatch for {name}")
    if file == "dispatch" then
      let (limbs, pc) := if size == 1291 then (4, 990) else (7, 1711)
      unless reprStr d.V.vars == reprStr (decodeLayout limbs).vars && d.ext.isNone &&
          d.dirs.isEmpty && !d.peers && !d.paired do
        throw (IO.userError s!"Unexpected decode layout for {name}")
      unless checkDecodeTail limbs (d.body.drop pc) do
        throw (IO.userError s!"Uncertified decode suffix for {name}")
      let some t := DecodeTail.extract? (d.body.drop pc)
        | throw (IO.userError "Missing decode tail")
      unless Formula.matchesDecision limbs t do
        throw (IO.userError s!"Incorrect mixed-radix dataflow for {name}")
    if let some pc := target then
      unless decide (d.body[pc]? = some (none,.exit)) do
        throw (IO.userError s!"Missing exit for {name}")
    IO.println s!"Decoded {file}.ptx {name} ({size} lines)"

def main : IO Unit := do
  check "pe" "pe_mac" 21 (some macBody)
  check "pe" "pe_factor" 18 (some factorBody)
  check "dispatch" "_ZN6explut2pe7executeINS0_2PEILi4ELi24EE8peDecodeEEEvT_i"
    1291 (some (phaseHead 4 1289 36864 74752)) [.ntid .x,.ctaid .x,.tid .x] (some 1289)
  check "dispatch" "_ZN6explut2pe7executeINS0_2PEILi7ELi126EE8peDecodeEEEvT_i"
    2654 (some (phaseHead 7 2652 263424 528640)) [.ntid .x,.ctaid .x,.tid .x] (some 2652)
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
  check "probes" "scaled_root" 165 (some scaledRootBody)
  check "digits" "rns_digits" 39 (some digitsBody)
  check "signed" "signed_add" 61 (some signedAddBody)
  check "signed" "signed_sub" 64 (some signedSubBody)
  check "signed" "signed_div" 200 (some signedDivBody)
  check "signed" "signed_mul" 56 (some signedMulBody)
  check "sampler_step" "sampleg_update" 63 (some sampleGUpdateBody)
  check "sampler_step" "ldl_scale" 78 (some ldlScaleBody)
  check "stage" "stage_mul" 25 (some stageMulBody) [.tid .x]
  check "stage" "stage_dif" 39 (some stageDifBody) [.tid .x]
  check "stage" "stage_dit" 39 (some stageDitBody) [.tid .x]
  check "stage" "stage_dc" 38 (some stageDcBody) [.tid .x]
  check "stage" "stage_aut" 26 (some stageAutBody) [.tid .x]
  check "probes" "lookup" 46 (some lookupBody)
  check "preimage" "_Z11setupKernelPKN6explut3pre7SamplerILm4ELm3ELm2ELm2ELi2ELi8EE5InputEPNS2_7OfflineEPi"
    3849 (some setupScaleHead) [.tid .x,.ctaid .x] (some 3847)
  check "preimage" "_Z14preimageKernelPKN6explut3pre7SamplerILm4ELm3ELm2ELm2ELi2ELi8EE5InputEPKNS2_7OfflineEPKmSA_mmPNS2_4DrawEPi"
    11324 (some sampleGridHead) [.ctaid .x,.ntid .x,.tid .x] (some 11322)
