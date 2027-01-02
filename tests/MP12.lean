import Front.Prog
import SigabaNeoStd.Lattices.GPU.Trapdoor.Accumulator
import SigabaNeoStd.Lattices.GPU.Trapdoor.Ballot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Decision
import SigabaNeoStd.Lattices.GPU.Trapdoor.Reduction
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Dot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Uniform
import SigabaNeoStd.Lattices.GPU.Trapdoor.Wide
import SigabaNeoStd.Lattices.Trapdoor.MP12.Tape
import SigabaNeoStd.Lattices.Trapdoor.MP12.Dyadic

/-! Regressions for the finite Gaussian samplers. -/

open SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.Trapdoor.MP12

-- Both radix and dimension affect the word counts without changing images.
private def testShape : Shape := ⟨2,1024,31,[⟨2013265921,1340477990⟩],1340477990,1154101769,{}⟩
private def lastWord : WordTape := fun _ => ⟨2^64-1, by decide⟩
#guard Uniform.sample lastWord 1 0 1 == some 0
#guard Uniform.sample lastWord 17 0 5 == none
#guard Uniform.sample (fun i => if i = 4 then 35 else lastWord i) 17 0 5 == some 1
#guard testShape.keyWords == 13647872
#guard testShape.perturbWords == 1122243
#guard testShape.onlineWords == 917504
#guard testShape.proposalWords == 1
#guard ({testShape with base := 3}).proposalWords == 2
#guard ({testShape with base := 3}).digitHalf == 8
#guard ({testShape with base := 256}).digitHalf == 4
#guard ({testShape with base := 4294967295, digits := 60}).gadgetWords == 2184

-- Multi-limb division preserves every distance bit up to the saturation threshold.
#guard Fixed.quotient (2^300) (2^299) == 2^225
#guard Fixed.quotient (2^383-1) (2^376) == 64*2^224

-- A full four-way reduction and the last partial slice.
#guard Transform.Dot.run 2013265921 (fun _ : Fin 196 ↦ 2013265920)
  (fun _ ↦ 2013265920) 5 == 201
#guard Transform.Dot.run 1811939329 (fun _ : Fin 31 ↦ 1811939328)
  (fun _ ↦ 1) 30 == 1811939328

-- Exercise all four reduction policies, including multiple flushes.
private def checkSlices (p n : ℕ) :=
  Transform.Dot.run p (fun _ : Fin n ↦ p-1) (fun _ ↦ p-1) (p-1) == n-1
#guard checkSlices (2^61-1) 523
#guard checkSlices (2^62-57) 129
#guard checkSlices (2^63-25) 29
#guard checkSlices (2^64-59) 23

#guard (decode (2^21) (2^38-1, 7, 0, 0, 0)).2.2.1.val == 2^21-1
#guard (decode (2^22) (2^38-1, 7, 0, 0, 0)).2.2.1.val == 7
#guard (decode 4 (-1, -1, -1, -1, -1)).2.2.2.val == 2^192-1

-- Halfway between the two words nearest to one, on each side of the
-- exponent boundary. The negative result exercises the sign separately.
open Lachesis.Float in
#guard f64.round .rm false false (.num false (2^54-1) 1 (-54)) == some 0x3fefffffffffffff
open Lachesis.Float in
#guard f64.round .rp false false (.num false (2^54-1) 1 (-54)) == some 0x3ff0000000000000
open Lachesis.Float in
#guard f64.round .rn false false (.num true (2^53+1) 1 (-53)) == some 0xbff0000000000000
open Lachesis.Float in
#guard f64.round .rn false false (.num false (2^53+3) 1 (-53)) == some 0x3ff0000000000002

-- Word conversion in the white, gadget and perturbation paths.
#guard Double.PTX.inputsOf (.white (2^22) (2^22)) == (0x3ff0000000000000, 0x3ff0000000000000)
#guard Double.PTX.inputsOf (.gadget (2^96) (2^62) (2^62) (2^34)) ==
  (0x3ff0000000000000, 0x3ff0000000000000)
-- Non-exact reciprocal and a distance spanning both 64-bit words.
#guard Double.PTX.inputsOf (.gadget (2^64+1) 4486458569635917903 17131320995279775185 (2^9)) ==
  (0x3ef1b59e1c3869a6, 0x3ef1b59e1c3869ad)
#guard Double.PTX.endpoints ⟨0,0⟩ == (0,0x3df0000000000000)

-- Exact zero, the last prefix, the range guard, and a straddling interval.
#guard Double.PTX.test 0 0 0 0 == some true
#guard Double.PTX.test 0 0 0 (2^26-1) == none
#guard Double.PTX.test 0 0 16 0 == some false
#guard Double.PTX.test 0x4050000000000000 0x4050000000000000 0 0 == some false
#guard Double.PTX.test 0x404fffffffffffff 0x4050000000000000 0 0 == none
#guard Double.PTX.test 0x404fffffffffffff 0x4050000000000000 0 1 == some false
#guard Double.PTX.test 0x3ff0000000000000 0x3ff0000000000000 0 3000000 == some false

#guard Planes.window (-3) 178 168 24 == 2^24-3072
#guard Planes.window (-3) 178 192 24 == 2^24-1
#guard (List.range 65).all fun gap =>
  let r := fun j => if j = 1 then (-(2^48)-5 : ℤ) else if j = 0 then 1 else 0
  Planes.result gap r == Planes.planeSum r / 2^gap
#guard Planes.result 36 (fun j ↦ if j = 0 then -1 else 0) == -1
#guard Accumulator.addTerm 0 (-1) 0 == 2^352-1
#guard Accumulator.addTerm (2^352-1) 1 0 == 0
#guard Accumulator.addTerm (2^250+3) (-(2^99)-1) 151 == 2^352-2^151+3

-- A group stops at the earliest tie or acceptance. The zero ballot
-- consumes a complete group even at the end of a short buffer.
#guard Lanes.first (Lanes.ballot (fun i ↦ i == 5 || i == 2) 8) 8 == 2
#guard Lanes.first 0 8 == 8
#guard Lanes.index (0x24 <<< 24) == 26

-- Signed split across both shuffle words and the two levels of a 256-thread block.
#guard Reduction.transfer (-(2^127)) == -(2^127)
#guard Reduction.transfer (2^127-1) == 2^127-1
#guard Reduction.block (fun j ↦ ((j : ℤ)-128) * 2^75) == -2^82

-- Carry and borrow through the full eight-word buffer.
#guard Fixed.Wide.add 8 (2^256-1) 1 == 0
#guard Fixed.Wide.sub 8 0 1 0 == 2^256-1
#guard Fixed.Wide.ge 8 (2^224) (2^224-1)
#guard Fixed.Wide.shl 8 (2^255+2^31) 0 == 2^32
#guard Fixed.Wide.product 8 (2^256-1) (2^256-1) 8 == (2^256-1)^2

-- Exercise the tape format on tiny examples. The statistical theorem
-- uses the much larger public parameter bound.
#guard Dyadic.attemptVal 1 (List.replicate 28 false) == some 0
#guard Dyadic.attemptVal 1 (true :: List.replicate 27 false) == some (-1)
#guard Dyadic.attemptVal 1 ([false, true, true] ++ List.replicate 25 false) == none
#guard Dyadic.readTape 1 (List.replicate (Dyadic.tapeBits 1) false) == 0
#guard Dyadic.readTape 1 (List.replicate 8 ([false, true, true] ++ List.replicate 25 false)).flatten == 0

open Lachesis Lachesis.Front in
private def examplePTX (body : String) (fns := "") : Except String KDecoded :=
  decodeKernelText (".version 9.1\n.target sm_89\n.address_size 64\n" ++ fns ++
    "\n.visible .entry k() { " ++ body ++ " ret; }")

-- Evaluate the emitted ALU sequence using the model's operand reads,
-- integer operations and register updates. The first register is %x.
open Lachesis Lachesis.Front in
private def aluExample (body : String) : Option Nat := do
  let k ← (examplePTX body).toOption
  let mut state : TState Reg := {}
  for (g, ins) in k.body do
    guard g.isNone
    match ins with
    | .alu op d xs =>
      let vs ← xs.mapM (TState.val noLaunch state)
      state := state.set d (op.apply vs)
    | .exit => return ← state.regs 0
    | _ => failure
  failure

-- The gadget sampler corrects an integer hint obtained with cvt.rmi.s64.f64.
-- Include signed fractions, the least subnormal, both saturations and NaN.
#guard aluExample ".reg .s64 %x; cvt.rmi.s64.f64 %x, 0dBFF4000000000000;" == some (2^64-2)
#guard aluExample ".reg .s64 %x; cvt.rmi.s64.f64 %x, 0d3FF4000000000000;" == some 1
#guard aluExample ".reg .s64 %x; cvt.rmi.s64.f64 %x, 0d8000000000000001;" == some (2^64-1)
#guard aluExample ".reg .s64 %x; cvt.rmi.s64.f64 %x, 0d43E0000000000000;" == some (2^63-1)
#guard aluExample ".reg .s64 %x; cvt.rmi.s64.f64 %x, 0dC3F0000000000000;" == some (2^63)
#guard aluExample ".reg .s64 %x; cvt.rmi.s64.f64 %x, 0d7FF8000000000000;" == some (2^63)
#guard aluExample ".reg .s64 %x; cvt.rni.s64.f64 %x, 0d4004000000000000;" == some 2

#guard aluExample
  ".reg .b64 %x; add.cc.s64 %x, -1, 1; addc.cc.u64 %x, %x, -1; addc.s64 %x, %x, 0;" ==
  some 1
#guard aluExample
  ".reg .b64 %x; sub.cc.u64 %x, 0, 1; subc.cc.s64 %x, %x, -1; subc.u64 %x, %x, 0;" ==
  some (2^64-2)
#guard aluExample
  ".reg .b32 %x; add.cc.u32 %x, -1, 1; addc.s32 %x, %x, 0;" ==
  some 1
#guard aluExample
  ".reg .b32 %x; sub.cc.s32 %x, 0, 1; subc.u32 %x, %x, 0;" ==
  some (2^32-2)
#guard aluExample
  ".reg .b32 %x; mad.lo.cc.u32 %x, -1, 1, 1; madc.hi.cc.u32 %x, -1, -1, 1; addc.u32 %x, %x, 0;" ==
  some 1

-- nvcc's wide division uses addc to observe the flag after subtraction.
-- A borrow clears CC.CF. The reverse transition consumes its complement.
#guard aluExample
  ".reg .b32 %x; sub.cc.u32 %x, 0, 1; addc.u32 %x, 0, 0;" == some 0
#guard aluExample
  ".reg .b32 %x; sub.cc.u32 %x, 1, 1; addc.u32 %x, 0, 0;" == some 1
#guard aluExample
  ".reg .b64 %x; sub.cc.u64 %x, 1, 0; addc.u64 %x, 0, 0;" == some 1
#guard aluExample
  ".reg .b64 %x; add.cc.u64 %x, -1, 1; subc.u64 %x, 0, 0;" == some 0
#guard aluExample
  ".reg .b32 %x; add.cc.u32 %x, 1, 1; subc.u32 %x, 0, 0;" == some (2^32-1)
#guard aluExample
  ".reg .b32 %x; sub.cc.u32 %x, 0, 1; subc.cc.u32 %x, -1, -1; addc.u32 %x, 0, 0;" ==
  some 0

open Lachesis Lachesis.Front in
private def callsExample :=
  examplePTX ".reg .b64 %x; .reg .pred %p; add.cc.u64 %x, 1, 1;
              @%p call f; call.uni f; addc.u64 %x, %x, 0;"
    ".func g() { .local .align 4 .b8 tmp[16]; st.local.u32 [tmp], 1; ret; }
     .func f() { call.uni g; ret; }"

-- Both direct sites pass through a nested call. Their local variables
-- have different addresses. The first guard skips all four clobbers.
open Lachesis Lachesis.Front in
private def callLayout : Bool := Id.run do
  let .ok k := callsExample | return false
  let [x, y] := k.V.vars | return false
  let stores := k.body.filterMap fun
    | (_, .st _ (.sp .local) _ (.imm a) _) => some a
    | _ => none
  let clobbers := fun (is : List (Guard Reg × Instr Reg)) => is.filterMap fun
    | (none, .havoc 1 r []) => some r
    | _ => none
  let some n := (k.body.findSome? fun
    | (some (_, false), .bra target) => some target
    | _ => none) | return false
  let some cc := (clobbers k.body).head? | return false
  return x.base != y.base && stores == [x.base, y.base] &&
    clobbers (k.body.take n) == List.replicate 4 cc &&
    clobbers (k.body.drop n) == List.replicate 4 cc

#guard callLayout
#guard (examplePTX "call f;" ".func f() { .shared .b32 buf; ret; }").toOption.isNone
#guard (examplePTX "call f;" ".func f() { call f; ret; }").toOption.isNone

private def checkRow (line : String) : IO Unit := do
  let some [n, d, k, r, t] := (line.splitOn " ").mapM String.toNat?
    | throw (IO.userError "invalid fixed-point test vector")
  unless 0 < d && d < 2^377 && n < 2^384 && k < 16 do
    throw (IO.userError s!"invalid operands {line}")
  unless r == Fixed.quotient n d && t == Fixed.cutoff r k && t == cutoff piUp r k do
    throw (IO.userError s!"fixed-point mismatch {line}")

private def checkPrefixes (path : String) : IO Unit := do
  let lines ← IO.FS.lines path
  unless lines.size == 17*(2*16+12)*6 do
    throw (IO.userError s!"incomplete binary64 vectors: {lines.size}")
  let mut seen := 0
  for line in lines do
    let some [l, h, b, p, actual] := (line.splitOn " ").mapM String.toNat?
      | throw (IO.userError "invalid binary64 test vector")
    if hp : p < 2^26 then
      let expected := match Double.PTX.test l h b ⟨p, hp⟩ with
        | some false => 0
        | some true => 1
        | none => 2
      unless b ≤ 16 && actual == expected do
        throw (IO.userError s!"binary64 comparison mismatch {line}, expected {expected}")
      seen := seen ||| (1 <<< actual)
    else throw (IO.userError s!"out-of-range prefix {p}")
  unless seen == 7 do throw (IO.userError "missing rejection, acceptance or tie")
  IO.println s!"Matched {lines.size} device comparisons with the Lean PTX model"

def main (args : List String) : IO Unit := do
  if let ["--prefix", path] := args then return ← checkPrefixes path
  let [path] := args | throw (IO.userError "expected a vector file or --prefix FILE")
  let lines ← IO.FS.lines path
  if lines.isEmpty then throw (IO.userError "empty test vector file")
  for line in lines do checkRow line
  IO.println s!"Matched {lines.size} CUDA header results with the Lean word model"
