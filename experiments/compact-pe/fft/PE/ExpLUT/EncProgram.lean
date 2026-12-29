import PE.ExpLUT.SweepProgram
import PE.ExpLUT.Impl
import PE.ExpLUT.ImplRead
import PE.ExpLUT.Impl.PaddedFlood

/-!
# The encryption program

The helper products use blocked convolution, the large input tensor uses
the packed transform, and small products use schoolbook multiplication.
The operational proofs use these same nodes, including array traffic.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun
open SigabaNeo SigabaNeo.Circuit

section

/-- The buffers of ring elements that `enc` uses. -/
inductive RB | mpk | one | sv | ct | sB | sw | g2 | x1 | Gc | VA | big | big2 | Cm | r1 | acc
  deriving DecidableEq

/-- The name of a buffer. -/
def RB.name : RB → String
  | .mpk => "mpk" | .one => "one" | .sv => "sv" | .ct => "ct" | .sB => "sB" | .sw => "sw"
  | .g2 => "g2" | .x1 => "x1" | .Gc => "Gc" | .VA => "VA" | .big => "big" | .big2 => "big2"
  | .Cm => "Cm" | .r1 => "r1" | .acc => "acc"

end

namespace Blocks

inductive Action where
  | add | sub | mul | half
  deriving DecidableEq

structure Units where
  mul : Op
  half : Op

def op (u : Units) : Action → Op
  | .add => ⟨WordAdd, WordAdd.tm⟩
  | .sub => ⟨WordSub, WordSub.tm⟩
  | .mul => u.mul
  | .half => u.half

def instr (u : Units) (a : Action) (i j r : Index) : Node :=
  .call (op u a) ["K"] [⟨"x1",i⟩,⟨"x1",j⟩] [⟨"x1",r⟩]

def bodyNode : List Node → Node
  | [n] => n
  | ns => .seq ns

def repeatNode (i : String) (sz : Size) (ns : List Node) : Node := .loop i sz (bodyNode ns)

end Blocks

namespace Blocks

/-- The two scalar units of the block convolution. -/
noncomputable def logUnits : Units := ⟨⟨LogMul, LogMul.tm⟩, ⟨WordHalf, WordHalf.tm⟩⟩

end Blocks

namespace Blocks

def ix (b : ℕ) (ts : List (String × Size) := []) : Index := ⟨.mul (.const b) "N", ts⟩

def extra (b : ℕ) (c : Size) (ts : List (String × Size) := []) : Index :=
  ⟨.add (.mul (.const b) "N") c, ts⟩

def wipe (u : Units) (b : ℕ) (sz : Size) : Node :=
  let r := ix b [("fi",1)]
  repeatNode "fi" sz [instr u .sub r r r]

def load (u : Units) (src : ℕ) : List Node :=
  [wipe u 0 (.mul 8 "N"),
   repeatNode "fj" "fb" [repeatNode "fi" "fm"
     [instr u .add (ix src [("fj","fm"),("fi",1)]) (ix 60) (ix 0 [("fj","fp"),("fi",1)])]]]

def atSlot (b : ℕ) (j : String) : Index := ix b [(j,"fp"),("fi",1)]

def feed (u : Units) (inv : Bool) (src dst : ℕ) : Node :=
  let a := atSlot dst "fk"
  let b := atSlot src "fj"
  let terms : List (String × Size) :=
    if inv then [("fi",1)] else [("fk","fs"),("fi",1)]
  repeatNode "fi" "fp" [instr u .add a b (ix 36 terms), instr u .add a b (extra 36 "fp" terms)]

def pull (u : Units) (inv : Bool) (dst : ℕ) : Node :=
  let source := if inv then ix 36 [("fk","fs"),("fi",1)] else extra 36 "fp" [("fi",1)]
  repeatNode "fi" "fp" [instr u .add source (ix 60) (atSlot dst "fk")]

def pass (u : Units) (inv : Bool) (src dst : ℕ) : Node :=
  let r := atSlot dst "fk"
  repeatNode "fk" "ft"
    [repeatNode "fi" "fp" [instr u .sub r r r],
     repeatNode "fj" "ft" [feed u inv src dst, pull u inv dst]]

def grid (u : Units) : Node :=
  let r := ix 36 [("fi",1),("fj",1)]
  repeatNode "fi" "fp" [repeatNode "fj" "fp"
    [instr u .mul (atSlot 8 "fk") (ix 16 [("fk","fp"),("fj",1)]) (ix 32),
     instr u .add r (ix 32) r]]

def pointwise (u : Units) : Node :=
  repeatNode "fk" "ft" [wipe u 36 (.mul 2 "fp"), grid u,
    repeatNode "fi" "fp"
      [instr u .add (ix 36 [("fi",1)]) (extra 36 "fp" [("fi",1)]) (atSlot 24 "fk")]]

def scatter (u : Units) : Node :=
  let r := ix 52 [("fk","fm"),("fi",1)]
  repeatNode "fk" "ft" [repeatNode "fi" "fa"
    [instr u .sub (atSlot 8 "fk") (extra 8 "fa" [("fk","fp"),("fi",1)]) (ix 32),
     instr u .add r (ix 32) r]]

def reduce3 (u : Units) : Node :=
  let r := ix 52 [("fi",1)]
  repeatNode "fi" "N" [
    instr u .sub r (ix 53 [("fi",1)]) (ix 32),
    instr u .add (ix 32) (ix 54 [("fi",1)]) r]

def normalize (u : Units) : Node :=
  let r := ix 52 [("fi",1)]
  repeatNode "fj" "flg" [repeatNode "fi" "N" [instr u .half r r r]]

def schedule (u : Units) : List Node :=
  [instr u .sub (ix 60) (ix 60) (ix 60)] ++
  load u 56 ++ [pass u false 0 8] ++ load u 57 ++
  [pass u false 0 16, pointwise u, pass u true 24 8, wipe u 52 (.mul 3 "N"),
   scatter u, reduce3 u, normalize u]

end Blocks

namespace Schoolbook

/-- Two rings of ordinary convolution buckets followed by one product slot. -/
def cell (bx byy : RB) (ix iy : Index) : Node := .seq [
  .call ⟨ShortMul, ShortMul.tm⟩ ["K"]
    [⟨bx.name, ⟨ix.base,ix.terms ++ [("ci",1)]⟩⟩, ⟨byy.name, ⟨iy.base,iy.terms ++ [("cj",1)]⟩⟩]
    [⟨"x1", ⟨.mul 2 "N",[]⟩⟩],
  .call ⟨WordAdd, WordAdd.tm⟩ ["K"]
    [⟨"x1", ⟨0,[("ci",1),("cj",1)]⟩⟩, ⟨"x1", ⟨.mul 2 "N",[]⟩⟩]
    [⟨"x1", ⟨0,[("ci",1),("cj",1)]⟩⟩]]

def grid (bx byy : RB) (ix iy : Index) : Node :=
  .loop "ci" "N" (.loop "cj" "N" (cell bx byy ix iy))

end Schoolbook

namespace Schoolbook.CoeffZip

/-- Add an inner loop counter to a ring-aligned index. -/
def atWord (i : Index) : Index := ⟨i.base, i.terms ++ [("zi", 1)]⟩

def op : Bool → Op
  | false => ⟨WordAdd, WordAdd.tm⟩
  | true => ⟨WordSub, WordSub.tm⟩

def ringNode (subtract : Bool) (a b dst : RB) (i j k : Index) : Node :=
  .loop "zi" "N" (.call (op subtract) ["K"]
    [⟨a.name, atWord i⟩, ⟨b.name, atWord j⟩] [⟨dst.name, atWord k⟩])

end Schoolbook.CoeffZip

namespace Schoolbook

def clearIndex : Index := ⟨0,[("half", "N")]⟩

def clear : Node := .loop "half" 2
  (CoeffZip.ringNode true .x1 .x1 .x1 clearIndex clearIndex clearIndex)

def foldAt (bo : RB) (d : Index) : Node :=
  CoeffZip.ringNode true .x1 .x1 bo ⟨0,[]⟩ ⟨"N",[]⟩ d

def foldHigh (bo : RB) : Node := foldAt bo ⟨0,[("col","N")]⟩

def columns (pair : Bool) (sz : Size) (bx bo : RB) (i j : Index) : Node :=
  .loop "col" sz (.seq ([clear, grid bx .mpk ⟨0,[]⟩ i, foldHigh bo] ++
    (if pair then [CoeffZip.ringNode false bo .mpk bo ⟨0, [("col", "N")]⟩ j ⟨0, [("col", "N")]⟩] else [])))

end Schoolbook

namespace Blocks

/-- Each column stages the short ring `bx[0]` at `x1[56]` and the public ring at `x1[57]`. It runs
the block schedule, copies `x1[52]` to `bo[col]` and adds the paired public ring. -/
def altBlockCols (u : Units) (sz : Size) (bx bo : RB) (i j : Index) : Node :=
  .loop "col" sz (.seq (([.copy ⟨RB.x1.name, ix 56⟩ ⟨bx.name, ⟨0, []⟩⟩ "N",
      .copy ⟨RB.x1.name, ix 57⟩ ⟨RB.mpk.name, i⟩ "N"] ++ schedule u) ++
    [.copy ⟨bo.name, ⟨0, [("col", "N")]⟩⟩ ⟨RB.x1.name, ix 52⟩ "N",
     Schoolbook.CoeffZip.ringNode false bo .mpk bo ⟨0, [("col", "N")]⟩ j ⟨0, [("col", "N")]⟩]))

end Blocks

section

def zipIndex : Index := ⟨0, [("col", "N")]⟩

def subColumns : Node := .loop "col" "CD"
  (Schoolbook.CoeffZip.ringNode true .big .big2 .big zipIndex zipIndex zipIndex)

def addColumns (sz : Size) (b : RB) (idx : Index) : Node := .loop "col" sz
  (Schoolbook.CoeffZip.ringNode false b .ct .ct zipIndex idx idx)

/-- Subtract the prefix of `b` from a block of `a` and write it at the same offset in
`dst`. In-place subtraction is valid because each column reads beyond the written prefix. -/
def subAt (sz : Size) (a b dst : RB) (idx : Index) : Node := .loop "col" sz
  (Schoolbook.CoeffZip.ringNode true a b dst idx zipIndex idx)

/-- In-place block subtraction `a[col] ← a[col] - b[col]` for `col < sz`, one coefficient
at a time. The destination overwrites the first operand. -/
def subInto (sz : Size) (a b : RB) : Node := .loop "col" sz
  (Schoolbook.CoeffZip.ringNode true a b a zipIndex zipIndex zipIndex)

end

namespace Doubling

def emit : Node := .seq [
  .copy ⟨"g2",⟨0,[("r", .mul "K" "N"), ("i","N")]⟩⟩ ⟨"x1",⟨0,[("r","N")]⟩⟩ "N",
  .call ⟨RAdd,RAdd.tm⟩ [1,"N","K"]
    [⟨"x1",⟨0,[("r","N")]⟩⟩, ⟨"x1",⟨0,[("r","N")]⟩⟩]
    [⟨"x1",⟨0,[("r","N")]⟩⟩]]

def expand : Node := .loop "r" 2 (.loop "i" "K" emit)

/-- With multiplier one, a single copy supplies both starting values. -/
def copySeed (b : RB) : Node :=
  .copy ⟨"x1", ⟨0, []⟩⟩ ⟨b.name, ⟨0, []⟩⟩ (.mul 2 "N")

end Doubling

namespace AutScatter
open Schoolbook

/-- Scratch position `h W + r (1 + 2 N/W)`. -/
def sIdx : Index := ⟨0, [("h", "W"), ("r", .add 1 (.mul 2 "NW"))]⟩

/-- Source coefficient `h W + r` of ring `col`. -/
def dIdx : Index := ⟨0, [("col", "N"), ("h", "W"), ("r", 1)]⟩

def clearIdx : Index := ⟨0, [("half", "N")]⟩

/-- Zero three rings of scratch. -/
def clear3 (sc : RB) : Node :=
  .loop "half" 3 (CoeffZip.ringNode true sc sc sc clearIdx clearIdx clearIdx)

/-- Accumulate every coefficient of ring `col` of `bd` at its scratch position. -/
def scatter (sc bd : RB) : Node :=
  .loop "r" "W" (.loop "h" "NW"
    (.call ⟨WordAdd, WordAdd.tm⟩ ["K"] [⟨sc.name, sIdx⟩, ⟨bd.name, dIdx⟩] [⟨sc.name, sIdx⟩]))

/-- Ring `col` of `bd` becomes `scratch₀ − scratch₁ + scratch₂`. -/
def fold1 (sc bd : RB) : Node :=
  CoeffZip.ringNode true sc sc bd ⟨0, []⟩ ⟨"N", []⟩ zipIndex

def fold2 (sc bd : RB) : Node :=
  CoeffZip.ringNode false bd sc bd zipIndex ⟨.mul 2 "N", []⟩ zipIndex

/-- One application of `σ_g`, `g = 1 + 2N/W`, to ring `col` of `bd`. -/
def round (sc bd : RB) : Node := .seq [clear3 sc, scatter sc bd, fold1 sc bd, fold2 sc bd]

/-- `σ_{g^{2^t}}` of each ring of a row: copy, then `2^t` rounds of `σ_g` in place. -/
def autScatter (sz : Size) (src dst sc : RB) (idx : Index) : Node :=
  .loop "col" sz (.seq [.copy ⟨dst.name, zipIndex⟩ ⟨src.name, idx⟩ "N",
    .loop "it" (.pow2 "t") (round sc dst)])

end AutScatter

namespace DigitPlane
open Schoolbook

def unpack (x : RB) : Node :=
  .call ⟨Unpack, Unpack.tm⟩ [1,"K"]
    [⟨x.name, ⟨0, [("r", .mul "C2" "N"), ("j", "N"), ("ci", 1)]⟩⟩]
    [⟨"x1", ⟨1, [("i", 1)]⟩⟩]

def scatter : Node :=
  .copy ⟨"VA", ⟨0, [("j", .mul "C2" "N"), ("r", .mul "K" "N"), ("i", "N"), ("ci", 1)]⟩⟩
    ⟨"x1", ⟨"K", []⟩⟩ 1

def transpose (x : RB) : Node :=
  .loop "j" "C2" (.loop "r" 2 (.loop "i" "K" (.loop "ci" "N" (.seq [unpack x, scatter]))))

end DigitPlane

namespace RowSeed

/-- Copy one ring into the second seed slot `x1[N]`. -/
def copyHigh (bc : RB) (ic : Index) : Node :=
  .copy ⟨"x1", ⟨"N", []⟩⟩ ⟨bc.name, ic⟩ "N"

/-- The seed slot `x1[r]`. -/
def seedIndex : Index := ⟨0, [("r", "N")]⟩

/-- Double the seed `x1[r]` one coefficient at a time. -/
def dblWords : Node := Schoolbook.CoeffZip.ringNode false .x1 .x1 .x1 seedIndex seedIndex seedIndex

/-- Emit the current seed `x1[r]` to `bo` at `d`, then double it with `dbl`. -/
def emitTo (bo : RB) (d : Index) (dbl : Node) : Node := .seq [
  .copy ⟨bo.name, d⟩ ⟨"x1", seedIndex⟩ "N", dbl]

def expandTo (bo : RB) (d : Index) (dbl : Node) : Node :=
  .loop "r" 2 (.loop "i" "K" (emitTo bo d dbl))

/-- The gadget cache index, so that `Doubling.expand` is an instance. -/
def cacheIndex : Index := ⟨0, [("r", .mul "K" "N"), ("i", "N")]⟩

/-- The row index `j C2 + r K + i` of the digit tensor product. -/
def rowIndex : Index := ⟨0, [("j", .mul "C2" "N"), ("r", .mul "K" "N"), ("i", "N")]⟩

end RowSeed

namespace Blocks.Stripes
open Grid

def toLocal (b : String) (base : ℕ) : Node :=
  .copy (ptr b) ⟨RB.x1.name,ix base⟩ (.mul 8 "N")

def toUnit : Node := .copy (ptr "U") (ptr RB.one.name) 1

def toOuter : Node := .copy ⟨RB.x1.name,ix 52⟩ (ptr "PZ") (.mul 8 "N")

def fullSchedule : List Node :=
  [toLocal "PX" 56,toUnit,Sweep.core,toOuter]

/-- Stage the short factor and a public column, compute the product in
the packed array, then add the matching public ring. -/
def columns (sz : Size) (bx bo : RB) (i j : Index) : Node :=
  .loop "col" sz (.seq (([.copy ⟨RB.x1.name, ix 56⟩ ⟨bx.name, ⟨0, []⟩⟩ "N",
      .copy ⟨RB.x1.name, ix 57⟩ ⟨RB.mpk.name, i⟩ "N"] ++ fullSchedule) ++
    [.copy ⟨bo.name, ⟨0, [("col", "N")]⟩⟩ ⟨RB.x1.name, ix 52⟩ "N",
     Schoolbook.CoeffZip.ringNode false bo .mpk bo ⟨0, [("col", "N")]⟩ j ⟨0, [("col", "N")]⟩]))

end Blocks.Stripes

section

/-- Read the payload of a canonical frame, starting at its first data bit. -/
def copyFrame (dst : String) (len base : Size) : Node :=
  .loop "j" len (.copy ⟨dst, ⟨0, [("j", 1)]⟩⟩ ⟨"ein", ⟨base, [("j", 2)]⟩⟩ 1)

/-- The parsing of the input and the constant `one`. -/
def encHead : List Node := [
  copyFrame "wM" "Lmpk" (.add (.mul 2 "Lg") 2),
  .call ⟨Pack, Pack.tm⟩ [(.mul "P" "N"), "K"] [{ buf := "wM", idx := { base := 0, terms := [] } }] [{ buf := "mpk", idx := { base := 0, terms := [] } }],
  copyFrame "wX" "Lx" (.add (.add (.mul 2 "Lg") (.mul 2 "Lmpk")) 3),
  .call ⟨Pack, Pack.tm⟩ [.kappa, 8] [{ buf := "wX", idx := { base := 0, terms := [] } }] [{ buf := "xb", idx := { base := 0, terms := [] } }],
  .copy ⟨"mu", ⟨0, []⟩⟩ ⟨"ein", ⟨.add (.add (.add (.mul 2 "Lg") (.mul 2 "Lmpk")) (.mul 2 "Lx")) 4, []⟩⟩ 1,
  .call ⟨MonoMul, MonoMul.tm⟩ ["N", "K", 1, 0] [{ buf := "zbit", idx := { base := 0, terms := [] } }] [{ buf := "one", idx := { base := 0, terms := [] } }]]

/-- Sample `CBD(η)` rings into `ct` at `base`, ring by ring, one coefficient per call. -/
def cbdCoefTiles (sz base : Size) : Node :=
  .loop "tile" sz (.loop "ci" "N"
    (.call ⟨SampleCBD, SampleCBD.tm⟩ [1, 1, "K", "eta"] []
      [⟨"ct", ⟨base, [("tile", "N"), ("ci", 1)]⟩⟩]))

/-- Sample the large error vectors in place, one coefficient per call. -/
def cbdTiles : Node := cbdCoefTiles "BC" 0

/-- Write a block in ring order, drawing the coefficients of each ring in order. -/
def floodTiles (sz : Size) (start : String) : Node :=
  .loop "tile" sz (.loop "ci" "N"
    (.call ⟨PaddedFlood, PaddedFlood.tm⟩ ["K", "fl"]
      [⟨"wC", ⟨0, []⟩⟩, ⟨"wC", ⟨0, []⟩⟩]
      [⟨"ct", ⟨.mul (.var start) "N", [("tile", "N"), ("ci", 1)]⟩⟩]))

/-- The samplers: `s` and the errors. -/
def encSamp : List Node := [
  .call ⟨SampleCBD, SampleCBD.tm⟩ [1, "N", "K", "eta"] [] [{ buf := "sv", idx := { base := 0, terms := [] } }],
  .copy { buf := "sv", idx := { base := "N", terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
  cbdTiles,
  cbdCoefTiles (.mul "J2" "C2") (.mul "ch" "N"),
  floodTiles (.mul "b" "CD") "cca",
  floodTiles (.mul .kappa "C2") "ccb",
  floodTiles (.mul .kappa "CD") "cci",
  floodTiles "C2" "cc0",
  .call ⟨SampleCBD, SampleCBD.tm⟩ [1, "N", "K", "eta"] [] [{ buf := "ct", idx := { base := (.mul "ccm" "N"), terms := [] } }]]

/-- Each call writes a tag, a bit and the zero that the next tag will replace. -/
def frameBit : Node :=
  .call ⟨Frame, Frame.tm⟩ [1]
    [{buf := "wC", idx := {base := 0, terms := [("j", 1)]}}]
    [{buf := "eout", idx := {base := 0, terms := [("j", 2)]}}]

def frameLoop : Node := .loop "j" "Lct" frameBit

/-- The output. -/
def encEnd : List Node := [
  .call ⟨Unpack, Unpack.tm⟩ [(.mul "Cc" "N"), "K"] [{ buf := "ct", idx := { base := 0, terms := [] } }] [{ buf := "wC", idx := { base := 0, terms := [] } }],
  frameLoop]

end

namespace EncAux
open Blocks RowSeed AutScatter

def digitIdx : Index := ⟨0, [("j", "N")]⟩

def seedBlock (src : RB) : Node := .seq (
  [.copy ⟨RB.x1.name, ix 56⟩ ⟨RB.VA.name, digitIdx⟩ "N",
   .copy ⟨RB.x1.name, ix 57⟩ ⟨src.name, ⟨0, []⟩⟩ "N"] ++
  schedule logUnits ++
  [.copy ⟨RB.x1.name, ⟨0, []⟩⟩ ⟨RB.x1.name, ix 52⟩ "N", copyHigh .VA digitIdx])

def gadgetRow (src : RB) : Node :=
  .seq [seedBlock src, expandTo .big2 rowIndex dblWords]

def gadget (src : RB) : Node := .loop "j" "G4" (gadgetRow src)

def cacheWords : Node := expandTo .g2 cacheIndex dblWords

def depth (neg : ℕ) : Size := if neg = 1 then "b" else 1

def powerRounds (neg : ℕ) : Node :=
  .loop "d" (depth neg) (.loop "it" (.pow2 (.add "t" "d")) (round .big2 .sw))

def secretAut (neg : ℕ) : Node :=
  .loop "col" 1 (.seq [.copy ⟨RB.sw.name, zipIndex⟩ ⟨RB.sv.name, zipIndex⟩ "N",
    powerRounds neg])

end EncAux

section
open Blocks RowSeed EncAux

def encPre : List Node := [
  altBlockCols logUnits "BC" .sv .sB
    ⟨0, [("col", "N")]⟩
    ⟨.mul "BC" "N", [("col", "N")]⟩,
  addColumns "BC" .sB zipIndex]

/-- Half a round of the first loop: the helper `h_{2t + neg}`, with the two-row public
product computed by the schoolbook columns into `big`. Subtract the gadget in place and
accumulate the result into the helper ciphertext, one coefficient at a time. -/
def halfL1 (neg : ℕ) (bm bc : Size) : List Node := [
  secretAut neg,
  .copy { buf := "sw", idx := { base := "N", terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
  Doubling.copySeed .sw,
  Doubling.expand,
  Schoolbook.columns true "C2" .sv .big
    ⟨.mul bm "N", [("t", .mul (.mul 2 "M4") "N"), ("col", "N")]⟩
    ⟨.mul (.add bm "C2") "N", [("t", .mul (.mul 2 "M4") "N"), ("col", "N")]⟩,
  subInto "C2" .big .g2,
  addColumns "C2" .big ⟨bc, [("t", .mul (.mul 2 "C2") "N"), ("col", "N")]⟩]

/-- The body of the first loop (the helpers). -/
def encL1 : List Node :=
  halfL1 0 "oH" (.mul "ch" "N") ++
  halfL1 1 (.add "oH" "M4") (.mul (.add "ch" "C2") "N")

/-- The body of the second loop (the digit encodings of `C_{g_t}`). -/
def encL2 : List Node := [
  secretAut 0,
  AutScatter.autScatter "M4" .mpk .Gc .big2
    ⟨.mul (.add "oH" "M4") "N", [("t", .mul (.mul 2 "M4") "N"), ("col", "N")]⟩,
  AutScatter.autScatter "C2" .ct .x1 .big2
    ⟨.mul (.add "ch" "C2") "N", [("t", .mul (.mul 2 "C2") "N"), ("col", "N")]⟩,
  subAt "C2" .Gc .x1 .Gc ⟨.mul "C2" "N", [("col", "N")]⟩,
  DigitPlane.transpose .Gc,
  Blocks.altBlockCols Blocks.logUnits "CD" .sw .big
    ⟨.mul "oAaut" "N", [("t", .mul "AD" "N"), ("col", "N")]⟩
    ⟨.mul (.add "oAaut" "CD") "N", [("t", .mul "AD" "N"), ("col", "N")]⟩,
  gadget .sw,
  subColumns,
  addColumns "CD" .big
    ⟨.mul "cca" "N", [("t", .mul "CD" "N"), ("col", "N")]⟩]

/-- The body of the third loop (the attribute ciphertexts). -/
def encL3 : List Node := [
  .call ⟨MonoMul, MonoMul.tm⟩ ["N", "K", 8, "S"] [{ buf := "xb", idx := { base := 0, terms := [("t", 1)] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
  Schoolbook.clear,
  Schoolbook.grid .sv .r1 ⟨0, []⟩ ⟨0, []⟩,
  Schoolbook.foldAt .x1 ⟨0, []⟩,
  RowSeed.copyHigh .r1 ⟨0, []⟩,
  cacheWords,
  Schoolbook.columns false "C2" .sv .big
    ⟨.mul "oa" "N", [("t", .mul "C2" "N"), ("col", "N")]⟩ ⟨0,[]⟩,
  subInto "C2" .g2 .big,
  addColumns "C2" .g2 ⟨.mul "ccb" "N", [("t", .mul "C2" "N"), ("col", "N")]⟩,
  .copy { buf := "Cm", idx := { base := 0, terms := [] } } { buf := "mpk", idx := { base := (.mul "oa" "N"), terms := [("t", (.mul "C2" "N"))] } } (.mul "C2" "N"),
  .copy { buf := "Cm", idx := { base := (.mul "C2" "N"), terms := [] } } { buf := "ct", idx := { base := (.mul "ccb" "N"), terms := [("t", (.mul "C2" "N"))] } } (.mul "C2" "N"),
  DigitPlane.transpose .Cm,
  Blocks.Stripes.columns "CD" .sv .big
    ⟨.mul "oAin" "N", [("t", .mul "AD" "N"), ("col", "N")]⟩
    ⟨.mul (.add "oAin" "CD") "N", [("t", .mul "AD" "N"), ("col", "N")]⟩,
  gadget .sv,
  subColumns,
  addColumns "CD" .big
    ⟨.mul "cci" "N", [("t", .mul "CD" "N"), ("col", "N")]⟩]

/-- `c₀` and `c_m`. -/
def encTail : List Node := [
  Doubling.copySeed .sv,
  Doubling.expand,
  Schoolbook.columns true "C2" .sv .big
    ⟨.mul "oA0" "N", [("col", "N")]⟩
    ⟨.mul (.add "oA0" "C2") "N", [("col", "N")]⟩,
  subAt "C2" .big .g2 .x1 zipIndex,
  addColumns "C2" .x1 ⟨.mul "cc0" "N", [("col", "N")]⟩,
  Schoolbook.columns true 1 .sv .r1
    ⟨.mul "od" "N", [("col", "N")]⟩
    ⟨.mul (.add "od" 1) "N", [("col", "N")]⟩,
  .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "r1", idx := { base := 0, terms := [] } }, { buf := "ct", idx := { base := (.mul "ccm" "N"), terms := [] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
  .call ⟨EncBit, EncBit.tm⟩ ["N", "K"] [{ buf := "mu", idx := { base := 0, terms := [] } }] [{ buf := "acc", idx := { base := 0, terms := [] } }],
  .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "r1", idx := { base := 0, terms := [] } }, { buf := "acc", idx := { base := 0, terms := [] } }] [{ buf := "ct", idx := { base := (.mul "ccm" "N"), terms := [] } }]]

def encBody : Node :=
  .seq (encHead ++ encSamp ++ encPre ++
    [.loop "t" "b" (.seq encL1), .loop "t" "b" (.seq encL2), .loop "t" .kappa (.seq encL3)] ++
    encTail ++ encEnd)

end

end AdvancedCryptography.ExpLUT.Arch.EncRun
