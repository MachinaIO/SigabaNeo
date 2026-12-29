import PE.ExpLUT.Impl.WideDigit
import PE.ExpLUT.Impl.LogHalf

/-! # The second transform, with interleaved digit products -/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit

namespace Grid

def ell : Size := .clog2 (.add .kappa 1)
def freqCount : Size := .mul 2 (.pow2 (.clog2 (.add ell 8)))

def ptr (b : String) (base : Size := 0) : Ref := ⟨b,base,[]⟩
def cell (b : String) (i : String := "c") (base : Size := 0) : Ref := ⟨b,base,[(i,1)]⟩

def add (dst x y : Ref) : Node := .call ⟨WordAdd,WordAdd.tm⟩ ["K"] [x,y] [dst]
def sub (dst x y : Ref) : Node := .call ⟨WordSub,WordSub.tm⟩ ["K"] [x,y] [dst]
def half (dst x : Ref) : Node := .call ⟨WordHalf,WordHalf.tm⟩ ["K"] [x,x] [dst]
def low (dst x : Ref) : Node := .call ⟨WideDigit,WideDigit.tm⟩ ["K",1,0] [x] [dst]
def times (dst x y : Ref) : Node := .call ⟨ShortMul,ShortMul.tm⟩ ["K"] [x,y] [dst]

def start : Node := .seq [
  sub (ptr "O") (ptr "U") (ptr "U"),
  .copy (ptr "B") (ptr "U") 1,
  .loop "b0" "T" (add (ptr "B") (ptr "B") (ptr "B")),
  half (ptr "B") (ptr "B"),
  .loop "c" "T" (.seq [
    .copy (cell "H") (ptr "O") 1,
    .copy (cell "R") (ptr "O") 1,
    .copy (cell "Q" "c" "F") (ptr "O") 1]),
  .copy (ptr "H") (ptr "U") 1,
  .loop "c" "F" (.seq [
    .copy (cell "H" "c" "T") (cell "H") 1,
    add (cell "Q") (cell "X") (ptr "B"),
    .copy (cell "R" "c" "T") (cell "Y") 1,
    .copy (cell "R" "c" (.add "T" "F")) (ptr "O") 1,
    .copy (cell "V") (cell "Y") 1,
    .copy (cell "V" "c" "F") (ptr "O") 1]),
  .copy (ptr "L") (ptr "Q") "T",
  .loop "c" (.mul 2 "F") (.copy (cell "A") (ptr "O") 1)]

/-- On the last digit of a word, advance Q one stripe and reload L.
The pulse at r+1 is exactly bit d of the bias. -/
def tick : Node :=
  let endBit := cell "H" "r" 1
  let l := cell "L"
  let d := cell "Dg"
  let v := cell "V"
  let a := cell "A"
  let r := cell "R" "c" "T"
  let w := ptr "digitBit"
  .seq [
    .loop "c" "T" (.seq [
      low d l,
      sub l l d,
      half l l,
      sub d d endBit,
      .select l endBit (cell "Q" "c" "T") l]),
    .loop "c" "F" (.select (cell "Q") endBit (cell "Q" "c" "T") (cell "Q")),
    .loop "c" (.mul 2 "F") (.seq [
      .copy (cell "Dg" "c" "T") d 1,
      times w d v,
      add a a w,
      add v v v,
      .select (cell "J") endBit (cell "R") r,
      .select v endBit (cell "J") v]),
    .copy (ptr "R" "T") (ptr "J") (.mul 2 "F")]

def body : Node := .seq [
  start,
  .loop "r" "F" tick,
  .loop "c" "F" (add (cell "Z") (cell "A") (cell "A" "c" "F"))]

end Grid

namespace Slots
open Grid

def count : Size := .mul 2 (.pow2 ell)
def zero (dst : String) : Node := .loop "c" "F" (.copy (cell dst) (ptr "O") 1)
def scalar (dst src : String) : Node := .copy (ptr dst) (ptr src) 1
def halve (dst : String) : Node := half (ptr dst) (ptr dst)
def plus (dst src : String) : Node := add (ptr dst) (ptr dst) (ptr src)

/-- Right shifts copy into the displaced window. Left shifts read from it.
The temporary is cleared on both sides to implement zero extension. -/
def slide (rightward : Bool) (dst src amount : String) : Node :=
  let off := Size.pow2 "moveBit"
  let dstBase := if rightward then off else (0 : Size)
  let srcBase := if rightward then (0 : Size) else off
  .seq [
    .copy (ptr dst) (ptr src) "F",
    .loop "moveBit" "lgF" (.seq [
      .call ⟨WideDigit,WideDigit.tm⟩ ["K",1,"moveBit"] [ptr amount] [ptr "test"],
      .loop "c" (.mul 2 "F") (.copy (cell "tmp") (ptr "O") 1),
      .copy (ptr "tmp" dstBase) (ptr dst) "F",
      .loop "c" "F" (.select (cell dst) (ptr "test") (cell "tmp" "c" srcBase) (cell dst))])]

/-- A mask with the first amount cells zero and the rest one. -/
def mask (dst amount : String) : Node := slide true dst "ones" amount

def setup : Node := .seq [
  sub (ptr "O") (ptr "U") (ptr "U"),
  .loop "c" "F" (.copy (cell "ones") (ptr "U") 1),
  scalar "period" "U",
  .loop "g" "lgF" (plus "period" "period"),
  .loop "g" "lgT" (halve "period"),
  scalar "mid" "period", halve "mid",
  scalar "block" "mid", halve "block",
  scalar "stride" "period", .loop "g" "lgT" (halve "stride"),
  mask "outside" "period", mask "high" "mid", mask "tail" "block"]

def outerRef (b : String) (base : Size := 0) : Ref :=
  ⟨b,base,[("slot",.mul 2 "n"),("c",1)]⟩

def foldInput (b : String) : Node := .seq [
  zero "input",
  .loop "c" "n" (sub (cell "input") (outerRef b) (outerRef b "n"))]

def feedRow (inv : Bool) : Node :=
  if inv then
    .loop "c" "F" (.select (cell "row") (cell "outside") (ptr "O")
      ⟨"table",0,[("c","T"),("j",1)]⟩)
  else
    .seq [slide false "part" "input" "pos",
      .loop "c" "F" (.select (cell "row") (cell "tail") (ptr "O") (cell "part"))]

/-- Add a row and rotate the sum within its logical period. -/
def rotateRow (inv : Bool) : Node := .seq [
  feedRow inv,
  .loop "c" "F" (add (cell "sum") (cell "sum") (cell "row")),
  slide (!inv) "direct" "sum" "twiddle",
  slide inv "wrap" "sum" "other",
  .loop "c" "F" (.seq [
    add (cell "sum") (cell "direct") (cell "wrap"),
    .select (cell "sum") (cell "outside") (ptr "O") (cell "sum")]),
  plus "pos" "block"]

def saveRow (inv : Bool) : Node :=
  if inv then .seq [
    slide false "part" "sum" "mid",
    .loop "c" "F" (.seq [
      sub (cell "row") (cell "sum") (cell "part"),
      .select (cell "row") (cell "high") (ptr "O") (cell "row")]),
    slide true "part" "row" "target",
    .loop "c" "F" (add (cell "spread") (cell "spread") (cell "part")),
    plus "target" "block"]
  else .loop "c" "F" (.copy ⟨"table",0,[("c","T"),("k",1)]⟩ (cell "sum") 1)

def transform (inv : Bool) : Node := .seq [
  scalar "twiddle" "O",
  .loop "k" "T" (.seq [
    zero "sum", scalar "pos" "O",
    sub (ptr "other") (ptr "period") (ptr "twiddle"),
    .loop "j" "T" (rotateRow inv),
    saveRow inv,
    plus "twiddle" "stride"])]

def prepare (src dst : String) : Node := .seq [
  foldInput src, transform false, .copy (ptr dst) (ptr "table") "F"]

def finish : Node := .seq [
  .copy (ptr "table") (ptr "Z") "F",
  zero "spread", scalar "target" "O",
  transform true,
  .loop "c" "n" (.seq [
    sub (cell "sum") (cell "spread") (cell "spread" "c" "n"),
    add (cell "sum") (cell "sum") (cell "spread" "c" (.mul 2 "n"))]),
  .loop "g" "lgT" (.loop "c" "n" (half (cell "sum") (cell "sum"))),
  .loop "c" "n" (.seq [
    .copy (outerRef "PZ") (cell "sum") 1, .copy (outerRef "PZ" "n") (ptr "O") 1])]

def point : Node := .seq [setup, .loop "slot" count (.seq [
  prepare "PX" "X", prepare "PY" "Y", Grid.body, finish])]

end Slots

def localNames : List String :=
  ["U","X","Y","Z","B","O","digitBit","Q","H","L","Dg","R","V","J","A",
   "period","mid","block","stride","test","pos","twiddle","other","target","tmp",
   "ones","outside","high","tail","input","part","row","sum","direct","wrap","spread"]


def scratchNames := ["PX","PY","PZ","table"] ++ localNames

def scratchSize (b : String) : Size :=
  if b = "PX" ∨ b = "PY" ∨ b = "PZ" then .mul 8 "N"
  else if b = "table" then .mul "F" "T"
  else .mul 3 "F"

def scratchBuffers : List Buffer := scratchNames.map fun b => ⟨b,scratchSize b,"K"⟩


namespace SubGrid
open Grid

/-- Zero the first T cells of H, then extend it starting at D ≤ T. -/
def boot : Node := .seq [
  sub (ptr "O") (ptr "U") (ptr "U"),
  .copy (ptr "B") (ptr "U") 1,
  .loop "b0" "bits" (add (ptr "B") (ptr "B") (ptr "B")),
  half (ptr "B") (ptr "B"),
  .loop "c" "T" (.seq [
    .copy (cell "H") (ptr "O") 1,
    .copy (cell "R") (ptr "O") 1,
    .copy (cell "Q" "c" "F") (ptr "O") 1]),
  .copy (ptr "H") (ptr "U") 1,
  .loop "c" "F" (.seq [
    .copy (cell "H" "c" "bits") (cell "H") 1,
    add (cell "Q") (cell "X") (ptr "B"),
    .copy (cell "R" "c" "T") (cell "Y") 1,
    .copy (cell "R" "c" (.add "T" "F")) (ptr "O") 1,
    .copy (cell "V") (cell "Y") 1,
    .copy (cell "V" "c" "F") (ptr "O") 1]),
  .copy (ptr "L") (ptr "Q") "T",
  .loop "c" (.mul 2 "F") (.copy (cell "A") (ptr "O") 1)]

def kernel : Node := .seq [boot, .loop "r" "ticks" Grid.tick,
  .loop "c" "F" (add (cell "Z") (cell "A") (cell "A" "c" "F"))]
def oneSlot : Node := .seq [Slots.prepare "PX" "X", Slots.prepare "PY" "Y", kernel, Slots.finish]
def points : Node := .seq [Slots.setup, .loop "slot" Slots.count oneSlot]

end SubGrid
end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
