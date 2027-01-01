import SigabaNeoStd.GPU.Lachesis.Front.Prog
import SigabaNeoStd.Lattices.GPU.Trapdoor
import SigabaNeoStd.Lattices.Trapdoor.MP12.Tape

/-! Regressions for the finite Gaussian samplers. -/

open SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.Trapdoor.MP12

-- Boundary words in the production sm_89 kernels.
#guard (Compiled.modQ (2^64-1)).toNat == (2^64-1 : Nat) % 2013265921
#guard (Compiled.modAux (2^64-1)).toNat == (2^64-1 : Nat) % 1811939329
#guard Compiled.Digits.Init.piece (-1) 0 8 == 0xff0000
#guard Compiled.Digits.Init.piece (-1) 0 9 == 0xffffff
#guard Compiled.Digits.Init.piece (-1) 16 8 == 0xffffff
#guard Compiled.Digits.Init.lastPiece (2^64) 9 == 0x800000
#guard Compiled.Digits.Init.negative (2^64) 9 == 1
#guard Compiled.Digits.Init.lastPiece (-2^62) 30 == 0xffffff
#guard Compiled.WorkLayout.pitch 3 22 == 242*1024
#guard Compiled.WorkLayout.pitch 256 4 == 280*1024
#guard Compiled.WorkLayout.pitch 4294967295 60 == 660*1024
#guard Compiled.Digits.Advance.merge 0xffffff 0x800 == 0x800fff
#guard Compiled.Digits.Advance.signed 1823957850997653504 == 1823957850997653504
#guard Compiled.Digits.Advance.signed 1823957850997653505 == 0 - 1823957850997653504
#guard (Compiled.Uniform.mod5 (2^64-1)).toNat == 0
#guard (Compiled.Uniform.mod5 (2^64-2)).toNat == 4
#guard Layout.uniform 5 3 (fun _ => ⟨2^64-1,by decide⟩) == none
#guard Layout.uniform 5 3 (fun j => if j.val < 2 then ⟨2^64-1,by decide⟩ else 3) == some 3
#guard Compiled.center 1006632960 == 1006632960
#guard Compiled.center 1006632961 == (0 - 1006632960)
#guard Compiled.center 2013265920 == (0 - 1)
#guard Compiled.Lift.reduceWord 0xffffffff 1811939329 == 1811939328

-- Proposal splitting and the number of correction primes are independent.
#guard Lifting.components 64 == 1 && Recovery.corrections 64 60 == 2
#guard Lifting.components 65 == 2 && Recovery.corrections 65 6 == 1
#guard Compiled.Gadget.extraCount 4294967295 60 == 59
#guard Compiled.Gadget.extraCount 3 20 == 0

-- Every compiled schedule selects the expected digit window.
section
open Compiled
set_option maxRecDepth 8192
example : Digits.Init.kernel 3 31 = init_digits_s1_kernel := by rfl
example : Digits.Init.kernel 257 31 = init_digits_s8_kernel := by rfl
example : Digits.Init.kernel 513 31 = init_digits_s9_kernel := by rfl
example : Digits.Init.kernel 1025 31 = init_digits_s10_kernel := by rfl
example : Digits.Init.kernel 65537 31 = init_digits_s16_kernel := by rfl
example : Digits.Init.kernel 131073 31 = init_digits_s17_kernel := by rfl
example : Digits.Init.kernel 16777217 31 = init_digits_s24_kernel := by rfl
example : Digits.Init.kernel 33554433 31 = init_digits_s25_kernel := by rfl
end

-- Warp leaders must keep both halves, including a carry across the word boundary.
#guard Compiled.Sum.halves 17 (fun _ ↦ -2^64+1) 34 == 1
#guard Compiled.Sum.halves 17 (fun _ ↦ -2^64+1) 35 == 2^64-1
#guard Reduction.block (fun j ↦ if j = 255 then 2^64-1 else if j = 0 then 2 else 0) == 2^64+1
#guard Reduction.block (fun j ↦ if j = 225 then -2^80 else if j = 31 then 1 else 0) == 1-2^80
#guard Compiled.Sum.NormV.Data.image ⟨fun _ ↦ 2013265920,fun _ ↦ 1811939328⟩ 0 == -1
#guard Compiled.Sum.NormV.Data.terms ⟨fun _ ↦ 2013265920,fun _ ↦ 1811939328⟩ 31 123 255 == 1

section
open Compiled.Sum.DecisionFirst

-- The padded last tile contributes once. Split proposals use all three signed planes.
#guard (Data.mk 0 (fun _ i => if i < 124 then 1 else 0)).total 2 == 124
#guard (Data.mk 0 (fun j i => if i = 239 then (if j = 1 then -2 else 1) else 0)).total 257 ==
  1 - 2*256 + 256^2
-- Rejection includes the threshold, with the scale of each profile.
#guard tooLarge (initialWord 2 (2^86-1)) == 0
#guard tooLarge (initialWord 2 (2^86)) == 1
#guard tooLarge (initialWord 4294967295 (2^146-1)) == 0
#guard tooLarge (initialWord 4294967295 (2^146)) == 1
#guard statusOf (FP.code (some true)) == 0
#guard statusOf (FP.code (some false)) == 4
#guard statusOf (FP.code none) == 5
#guard Fixed.word (scaled 2 1) 6 == 65536
#guard Fixed.word (scaled 2 (2^111)) 9 == 0x80000000
#guard Fixed.word (scaled 2 (2^111)) 10 == 0
end

-- Refinements reuse one comparison. Only a retry consumes another proposal.
section
open Compiled.Sum.DecisionLoop Compiled.Retry
#guard poll (fun k => if k < 224 then 5 else 4) 0 224 == 4
#guard poll (fun k => if k = 0 then 1 else 0) 0 224 == 1
#guard poll (fun k => if k < 2 then 5 else 0) 0 224 == 0
#guard loop 128 (fun _ => 4) == none
#guard loop 128 (fun i => if i.val = 127 then 0 else 4) == some 127
#guard loop 128 (fun i => if i.val = 0 then 1 else 0) == none
end

-- Lane 255 of the last block visits the last Gram coefficient exactly once.
section
open Compiled Compiled.Sum.Norm
#guard pos 31 30 255 123 == 984063
#guard accum 31 (fun _ ↦ 2013265920) 30 255 124 == 124
#guard values 31 (fun _ ↦ 2013265920) (9805840+984063) == 1811939328
#guard [1, 4, 22, 31, 60].all fun w =>
  pos w (w-1) 255 (4*w-1) + 1 == w*w*1024 &&
  counter w (4*w-1) == 1 && counter w (4*w) == 0 &&
  KeyLayout.gramHi w + w*w*1024 == 2*rowIndex w &&
  KeyLayout.flagIndex w == 2*rowIndex w + 2
#guard 4 * KeyLayout.flagIndex 60 == 97206344
example : Subtract.kernel 2013265921 = subtract_zero_kernel := rfl
example : Subtract.kernel 2013265922 = subtract_one_kernel := rfl
example : Subtract.kernel 2013265923 = subtract_kernel := rfl
end

-- The complete key and abort bit travel together on the Fixed ports.
open SigabaNeo.Hardware in
example (b w : ℕ) (hw : w ≤ 60) :
    Agreement (trapdoorSample b w) (8 * Layout.keyWords w) (fun _ ↦ keyOutput b w) :=
  trapdoorSample_correct b hw

open SigabaNeo.Fixed in
example (b w : ℕ) (hb : 2 ≤ b) (hc : 2013265921 ≤ b^w) (hw : w ≤ 60)
    (x : Env []) (r : BitVec (trapdoorSample b w).circuit.coins) :
    readKeyOutput ((trapdoorSample b w).circuit.run x r) =
      Layout.trapGen b w (SigabaNeo.Hardware.tapeBytes
        (r.cast (trapdoorSample_correct b hw).coins).toFin) :=
  trapdoorSample_read hb hc hw x r

-- The sample port takes the unchanged output from the key generator.
section
open SigabaNeo.Hardware SigabaNeo.Lattices.Trapdoor.MP12.Profile

variable {b w : ℕ} {a : Public w} {t : Secret w} (h : Generated b a t) (u : Target)

example (r : BitVec (preimageSample b w).circuit.coins) :
    readPreimageOutput ((preimageSample b w).circuit.run (preimageInput (some (a,t)) u) r) =
      Layout.samplePre h u (tapeBytes (r.cast (preimageSample_coins b w)).toFin) :=
  preimageSample_read h u r

-- The execution and distribution theorems must keep both parameters free.
example (r : BitVec (preimageSample b w).circuit.coins) :
    Compiled.Sampler.Executes a t u b (tapeBytes (r.cast (preimageSample_coins b w)).toFin)
      (Gates.readOutputBits (((preimageSample b w).circuit.run
        (preimageInput (some (a,t)) u) r).get .here).data) :=
  Compiled.Sampler.preimage h u r

example :
    (uniformCoinBytes (preimageBytes b w)).map (Layout.output h u) =
      ((preimageSample b w).circuit.law (preimageInput (some (a,t)) u)).map
        (fun y => Gates.readOutputBits (y.get .here).data) :=
  Compiled.Sampler.distribution h u

example :
    (Host.samplePre h u).map (preimageOutput ∘ Layout.encode) =
      (preimageSample b w).circuit.law (preimageInput (some (a,t)) u) :=
  preimageSample_stream h u

example (hb : 2 ≤ b) (hc : 2013265921 ≤ b^w) (hw : w ≤ 60)
    (ask : Adaptive.Policy w) (k : ℕ) (hk : k ≤ 2^20) :
    Cslib.Probability.CloseTo (Adaptive.circuits b ask k) (Adaptive.ideal b ask k)
      (ENNReal.ofReal (1/2^128)) :=
  Adaptive.circuits_close hb hc hw ask k hk

-- The abort flag is above the signed little-endian payload.
#guard (Gates.outputBits (n := 2) ⟨false, fun _ ↦ 0⟩).toNat == 2^128
#guard (Gates.outputBits (n := 2) ⟨true, fun i ↦ if i == 0 then -1 else 2⟩).toNat == 3*2^64-1
#guard (Gates.readOutputBits (n := 1) (2^63)).x 0 == -2^63
end

-- The key threshold rejects the incomplete block at both moduli.
#guard Layout.uniform 5 1 (fun _ ↦ -1) == none
#guard Layout.uniform 5 2 (fun i ↦ if i = 0 then -1 else 7) == some 2
#guard Layout.uniform 2013265921 5 (fun _ ↦ -1) == none
#guard Layout.uniform 2013265921 5 (fun i ↦ if i.val < 4 then -1 else 2013265921) == some 0
#guard Layout.keyWords 31 == 13647872
#guard Layout.perturbWords 2 31 == 1122243
#guard Layout.onlineWords 2 31 == 917504

-- Both root tables, a full four-way reduction and the last partial slice.
#guard Transform.power 2013265921 1340477990 1024 == 2013265920
#guard Transform.power 1811939329 1154101769 1024 == 1811939328
#guard Transform.Dot.run 2013265921 (fun _ : Fin 196 ↦ 2013265920)
  (fun _ ↦ 2013265920) 5 == 201
#guard Transform.Dot.run 1811939329 (fun _ : Fin 31 ↦ 1811939328)
  (fun _ ↦ 1) 30 == 1811939328

-- Small and large offset paths, including the one-word boundary.
#guard Geometric.stepWords (Geometric.whiteHalf 2) == 1
#guard Geometric.stepWords (Geometric.whiteHalf 3) == 2
#guard Geometric.digitHalf 3 == 8
#guard Geometric.digitHalf 256 == 4
#guard Geometric.columnWords 2 31 == 896
#guard Geometric.columnWords 4294967295 60 == 2184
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

-- Extremal residues and sign extension in the integer decision path.
#guard Recovery.corrections 2 31 == 1
#guard Recovery.corrections 256 4 == 2
#guard Recovery.recover ((-(2:ℤ)^59 % Recovery.q).toNat)
  ((-(2:ℤ)^59 % Recovery.aux).toNat) == -(2:ℤ)^59
#guard Planes.window (-3) 178 168 24 == 2^24-3072
#guard Planes.window (-3) 178 192 24 == 2^24-1
#guard Planes.result (fun j ↦ if j = 0 then -1 else 0) == -1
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

open Lachesis.Front in
private def checkPtx (path : String) : IO Unit := do
  let text ← IO.FS.readFile path
  let some (.word ".version" :: .word _ :: .word ".target" :: tokens) := lex text
    | throw (IO.userError s!"invalid PTX header in {path}")
  let tops ← IO.ofExcept (targetsOf tokens >>= topsOf)
  let names := tops.filterMap fun | .entry name .. => some name | _ => none
  unless names.length == 19 do
    throw (IO.userError s!"expected 19 MP12 kernels in {path}, got {names.length}")
  for name in names do
    match decodeKernelText text (some name) with
    | .ok _ => pure ()
    | .error e => throw (IO.userError s!"cannot decode {name} in {path}, {e}")
  IO.println s!"Decoded all {names.length} kernels in {path}"

private def checkRow (line : String) : IO Unit := do
  let some [n, d, k, r, t] := (line.splitOn " ").mapM String.toNat?
    | throw (IO.userError "invalid fixed-point test vector")
  unless 0 < d && d < 2^249 && n < 2^256 && k < 16 do
    throw (IO.userError s!"invalid operands {line}")
  unless r == Fixed.quotient n d && t == Fixed.cutoff r k && t == cutoff piUp r k do
    throw (IO.userError s!"fixed-point mismatch {line}")

private def checkPrefixes (path : String) : IO Unit := do
  let lines ← IO.FS.lines path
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
  if let ["--ptx", path] := args then return ← checkPtx path
  let [path] := args | throw (IO.userError "expected a vector file, --prefix FILE or --ptx FILE")
  let lines ← IO.FS.lines path
  if lines.isEmpty then throw (IO.userError "empty test vector file")
  for line in lines do checkRow line
  IO.println s!"Matched {lines.size} CUDA header results with the Lean word model"
