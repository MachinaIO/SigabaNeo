import PE.ExpLUT.StripeCircuit

/-!
# The packed transform program

The definitions in this module are shared by the submitted circuit and the
operational proofs. A cell is a canonical ring coefficient. Every dynamic
address in the transform is implemented with sequential scans and copies.
The main entry point is `Sweep.core`. Its proof is in `FFTCore`.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
open SigabaNeo SigabaNeo.Circuit Stripes Stripes.Grid

namespace Sweep

inductive LaneOp where
  | copy (x : String)
  | add (x y : String)
  | sub (x y : String)
  | half (x : String)
  | digit (x : String) (bit : Size)
  | choose (c x y : String)
  | unit

def LaneOp.code (z : String) : LaneOp → Node
  | .copy x => .copy (cell z) (cell x) 1
  | .add x y => Grid.add (cell z) (cell x) (cell y)
  | .sub x y => Grid.sub (cell z) (cell x) (cell y)
  | .half x => Grid.half (cell z) (cell x)
  | .digit x bit => .call ⟨WideDigit,WideDigit.tm⟩ ["K",1,bit] [cell x] [cell z]
  | .choose c x y => .select (cell z) (cell c) (cell x) (cell y)
  | .unit => .copy (cell z) (ptr "U") 1

def scanTo (z : String) (o : LaneOp) : Node := .loop "c" "F" (o.code z)

end Sweep

namespace BitPlanes

def step (dst : String) (bit : Size) : Node := .seq [
  .call ⟨WideDigit,WideDigit.tm⟩ ["K",1,bit] [ptr "B"] [cell dst],
  add (ptr "B") (ptr "B") (ptr "U")]

def generate (dst : String) (len bit : Size) : Node := .seq [
  sub (ptr "B") (ptr "U") (ptr "U"),
  .loop "c" len (step dst bit)]

inductive Gate where
  | both | either | parity

end BitPlanes

namespace BitPlanes.Gate

def instruction (op : Gate) (z x y : String) : Node :=
  match op with
  | .both => .select (cell z) (cell x) (cell y) (cell x)
  | .either => .select (cell z) (cell x) (cell x) (cell y)
  | .parity => .seq [add (cell z) (cell x) (cell y), low (cell z) (cell z)]

def combine (op : Gate) (z x y : String) (len : Size) : Node :=
  .loop "c" len (op.instruction z x y)

end BitPlanes.Gate

namespace BitPlanes.Stream

def init (len : Size) : Node := .seq [
  sub (ptr "Q") (ptr "U") (ptr "U"),
  .loop "c" len (add (cell "Q" "c" 1) (cell "Q") (ptr "U"))]

end BitPlanes.Stream

namespace BitStage

inductive Mode where
  | route
  | plus
  | minus

def offset : Size := .pow2 "moveBit"

def acc := ptr "digitBit"

def forwardRef := cell "direct" "c" offset

def backwardRef := cell "wrap"

def finish (op : Mode) : List Node :=
  let scale := times acc (cell "Dg") acc
  let inc := add (cell "X") (cell "X") acc
  match op with
  | .route => [sub acc acc (cell "X"), scale, inc]
  | .plus => [scale, inc]
  | .minus => [scale, sub (cell "X") (cell "X") acc]

/-- A size expression in the enclosing environment can also index a wire. -/
def refAt (δ : Size) := cell "direct" "c" (.pow2 δ)

def bodyAt (δ : Size) (op : Mode) : Node := .seq (
  sub acc backwardRef (refAt δ) ::
  times acc (cell "H") acc ::
  add acc (refAt δ) acc ::
  finish op)

def nodeAt (δ : Size) (op : Mode) : Node := .seq [
  .copy (ptr "direct") (ptr "X") "F",
  .copy (ptr "wrap" (.pow2 δ)) (ptr "X") "F",
  .loop "c" "F" (bodyAt δ op)]

def body (op : Mode) : Node := .seq (
  sub acc backwardRef forwardRef ::
  times acc (cell "H") acc ::
  add acc forwardRef acc ::
  finish op)

def node (op : Mode) : Node := .seq [
  .copy (ptr "direct") (ptr "X") "F",
  .copy (ptr "wrap" offset) (ptr "X") "F",
  .loop "c" "F" (body op)]

end BitStage

namespace FlatPack.Wire

def pick (b : Bool) : Sweep.LaneOp :=
  if b then .choose "H" "X" "Dg" else .choose "H" "Dg" "X"

end FlatPack.Wire

namespace ShiftScan
open Sweep (scanTo)

def setup (W : Size) : Node := .seq [
  scanTo "L" .unit,
  scanTo "R" (.sub "L" "L"),
  .copy (ptr "L" "F") (ptr "R") "F",
  .copy (ptr "L" (.add "F" W)) (ptr "L") "F"]

def flag (H : Size) := cell "L" "moveBit" (.add "F" H)

def enable (H : Size) := Node.loop "c" "F"
  (.select (cell "direct") (flag H) (cell "direct") (flag H))

def controls (H : Size) := Node.seq [
  BitPlanes.generate "H" "F" "moveBit",
  BitPlanes.generate "direct" "F" (H + "moveBit"),
  enable H,
  BitPlanes.Gate.parity.combine "Dg" "direct" "R" "F",
  scanTo "R" (.sub "L" "H"),
  scanTo "R" (.choose "Dg" "R" "direct")]

def round (H : Size) := Node.seq [controls H, BitStage.node .route]

def node (W H : Size) := Node.seq [setup W, .loop "moveBit" W (round H)]

end ShiftScan

namespace FlatLeaf

def prepare : Node := .seq [
  .copy (ptr "B") (ptr "U") 1,
  .loop "d" "bits" (add (ptr "B") (ptr "B") (ptr "B"))]

def extract (i : Size) : Node :=
  .call ⟨WideDigit,WideDigit.tm⟩ ["K",1,i] [ptr "L"] [ptr "Dg"]

def tick : Node := .seq [
  extract "d",
  add (ptr "J") (ptr "A") (ptr "V"),
  .select (ptr "A") (ptr "Dg") (ptr "J") (ptr "A"),
  add (ptr "V") (ptr "V") (ptr "V")]

def core (x y : Ref) : Node := .seq [
  add (ptr "L") x (ptr "B"),
  .copy (ptr "V") y 1,
  sub (ptr "A") (ptr "B") (ptr "B"),
  .loop "d" "bits" tick,
  extract "bits",
  sub (ptr "J") (ptr "A") (ptr "V"),
  .select (ptr "A") (ptr "Dg") (ptr "A") (ptr "J")]

def input (z i : String) : Ref := ⟨z,0,[("r",8),(i,1)]⟩

def accum : Ref := ⟨"sum",0,[("r",16),("i",1),("k",1)]⟩

def slot (d : ℕ) : Ref := ⟨"sum",.const d,[("r",16),("k",1)]⟩

def pair : Node := .loop "r" "rows" (.seq [
  core (input "X" "i") (input "Y" "k"),
  add accum accum (ptr "A")])

def accumulate : Node := .loop "i" 8 (.loop "k" 8 pair)

def finish : Node := .loop "r" "rows" (.loop "k" 8 (
  sub (input "Z" "k") (slot 0) (slot 8)))

def clear : Node := .loop "c" (2*"F") (sub (cell "sum") (ptr "U") (ptr "U"))

def node : Node := .seq [prepare,clear,accumulate,finish]

end FlatLeaf

namespace Sweep

def constant (buf : String) (value : Size) : Node := .seq [
  sub (ptr buf) (ptr "U") (ptr "U"),
  .loop "increment" value (add (ptr buf) (ptr buf) (ptr "U"))]

def push : Node := .seq [
  .copy (ptr "spread" 1) (ptr "spread") "e",
  low (ptr "tmp") (ptr "spread"),
  sub (ptr "spread") (ptr "spread") (ptr "tmp"),
  half (ptr "spread") (ptr "spread"),
  add (ptr "spread") (ptr "spread") (ptr "tmp"),
  add (ptr "spread") (ptr "spread") (ptr "U")]

def pop : Node := .copy (ptr "spread") (ptr "spread" 1) "e"

end Sweep

namespace Sweep

def channel (right : Bool) : String := if right then "part" else "input"

def candidateSize : Size := .mul 2 (.add "split" 2) + "parity"

def stageCopy (side : Bool) : Node := .copy (ptr "X") (ptr (channel side)) "F"

def commitCell (side : Bool) : Node :=
  .select (cell (channel side)) (ptr "tmp") (cell (channel side)) (cell "X")

def commit (side : Bool) : Node := .loop "c" "F" (commitCell side)

def attempt (side : Bool) (op : Node) : Node := .seq [
  stageCopy side,op,constant "tmp" candidateSize,
  sub (ptr "tmp") (ptr "tmp") (ptr "spread"),commit side]

end Sweep

namespace Sweep

def walk (side : Bool) (op : Node) : Node :=
  .loop "split" "choices" (.loop "parity" 2 (attempt side op))

end Sweep

namespace Sweep

def climb (op : Node) : Node := .seq [walk false op,walk true op,push]

def rise (op : Node) : Node := .seq [
  constant "spread" "e", .loop "rise" "e" (climb op)]

def retreat (op : Node) : Node := .seq [pop,walk false op]

def fall (op : Node) : Node := .loop "fall" "e" (retreat op)

end Sweep

namespace Sweep

def transfer (toBuf fromBuf : String) : Node := .copy (ptr toBuf) (ptr fromBuf) "F"

def middle : Node := .seq [
  transfer "X" "input",transfer "Y" "part",FlatLeaf.node,transfer "input" "Z"]

def both (fwd rev : Node) : Node := .seq [rise fwd,middle,fall rev]

end Sweep

namespace Sweep.Router
open FlatPack.Wire

def plane (buf : String) (δ : Size) := BitPlanes.generate buf "F" δ

def maskNode (γ : Option Size) := match γ with
  | some a => plane "Dg" a
  | none => scanTo "Dg" .unit

def wire (δ : Size) (γ : Option Size) (op : BitStage.Mode) : Node :=
  .seq [plane "H" δ,maskNode γ,BitStage.nodeAt δ op]

def swapPair (reverse : Bool) (δ : Size) (k : ℕ) : Node :=
  let lo := wire δ (some (δ + .const k)) .route
  let hi := wire (δ + .const k) (some δ) .route
  .seq (if reverse then [lo,hi] else [hi,lo])

def pad (δ : Size) (b : Bool) : Node := .seq [
  plane "H" δ,scanTo "Dg" (.sub "X" "X"),scanTo "X" (pick b)]

end Sweep.Router

namespace Sweep.Router

def init (A M : Size) : Node := .seq [
  ShiftScan.setup A, .copy (ptr "R" M) (ptr "U") 1]

def high (rev : Bool) : Ref :=
  if rev then ptr "U" else ptr "R" (.add (.add "tick" "wireIndex") 1)

def markRef : Ref := ptr "L" (.add "F" "wireIndex")

def signal (rev : Bool) := Node.select (ptr "tmp") (high rev) markRef (high rev)

def mux : Node := .loop "c" "F" (.select (cell "X") (ptr "tmp") (cell "X") (cell "Y"))

end Sweep.Router

namespace Sweep.Router

def pair (rev : Bool) (B : Size) (k : ℕ) : Node := .seq [
  signal rev,scanTo "Y" (.copy "X"),swapPair rev (B + "wireIndex") k,mux]

def seek (B M : Size) (k : ℕ) : Node := .loop "wireIndex" M (pair false B k)

def plan (rev : Bool) (A B M : Size) (k : ℕ) : Node := .seq [
  init A M, if rev then .loop "wireIndex" M (pair true B k)
    else .loop "tick" M (seek B M k)]

end Sweep.Router

namespace Sweep.Router

def beta : Size := .add "split" 2

def lowBits : Size := beta+"parity"

def before : Size := .add (.mul 2 "choices") 3

def after : Size := .add (.mul 2 "choices") 4

def openRows := plan false candidateSize 0 before 3

def openCols := plan false 0 lowBits beta 2

def oddRows (rev : Bool) := plan rev (lowBits+1) 0 after 2

def flip : Node := wire (lowBits+2) none .route

def minus : Node := wire (lowBits+1) none .minus

def toFrequency : Node := .seq [
  openRows,openCols,pad lowBits false,pad (lowBits+1) false,pad (candidateSize+2) false]

def toChild : Node := .seq [minus,flip,oddRows true]

def fromChild : Node := .seq [
  oddRows false,flip,pad (lowBits+1) false,pad (lowBits+2) true]

end Sweep.Router

namespace MergeScan
open Sweep (scanTo)

def W : Size := .add (.add (.add "split" 2) "parity") 2

def levels : Size := .add (.add "split" 2) 1

def height : Size := .add "level" 1

def index : Size := .add "level" W

def offset : Size := .pow2 index

def selects : Node := .loop "c" "F" (.seq [
  .select (cell "Y") (cell "H") (cell "Y") (cell "X"),
  .select (cell "X") (cell "H") (cell "X") (cell "X" "c" offset)])

def pair : Node := .seq [
  BitPlanes.generate "H" "F" index,
  .copy (ptr "Y" offset) (ptr "X") "F",
  selects]

def round : Node := .seq [pair, ShiftScan.node W height, scanTo "X" (.add "Y" "X")]

def node : Node := .loop "level" levels round

end MergeScan

namespace NegateScan

def beta : Size := .add "split" 2

def columns : Size := .add (.add beta "parity") 2

def steps : Size := .add "split" 1

def wire (more : Bool) : Size :=
  if more then .add (.add "negBit" 1) columns else .add beta columns

def offset (more : Bool) : Size := .pow2 (wire more)

def ahead (more : Bool) := cell "wrap" "c" (offset more + offset more)

/-- Pay for forming addresses only once. The scalar counter is free
for use as the neighbor register during the subsequent rounds. -/
def seedLane : Node := .seq [
  .copy (cell "B") (ptr "tmp") 1,
  .call ⟨WideDigit,WideDigit.tm⟩ ["K",1,columns] [ptr "tmp"] [cell "Dg"],
  add (ptr "tmp") (ptr "tmp") (ptr "U")]

def seed : Node := .seq [
  sub (ptr "tmp") (ptr "U") (ptr "U"),
  .loop "c" "F" seedLane]

def lane (more : Bool) : Node := .seq (
  .call ⟨WideDigit,WideDigit.tm⟩ ["K",1,wire more] [cell "B"] [ptr "H"] ::
  .select (ptr "tmp") (ptr "H") (cell "wrap") (ahead more) ::
  .select (cell "X") (cell "Dg") (ptr "tmp") (cell "X") ::
  if more then [.select (cell "Dg") (ptr "H") (ptr "H") (cell "Dg")] else [])

def round (more : Bool) : Node := .seq [
  .copy (ptr "wrap" (offset more)) (ptr "X") "F",
  .loop "c" "F" (lane more)]

def node : Node := .seq [
  seed,
  .loop "negBit" steps (round true),
  round false]

end NegateScan

namespace MirrorScan
open Sweep (scanTo)

def route (bit : Size) : Node := .seq [
  .copy (ptr "direct") (ptr "X" (.pow2 bit)) "F",
  .copy (ptr "wrap" (.pow2 bit)) (ptr "X") "F",
  scanTo "direct" (.choose "H" "wrap" "direct"),
  scanTo "X" (.choose "Dg" "direct" "X")]

def rows : Size := .add (.add "split" 2) 1

def cols : Size := .add (.add (.add "split" 2) "parity") 2

def target : Size := .add "mirrorBit" cols

def top : Size := .add (.add "split" 2) cols

def marker (high : Bool) : Ref :=
  ⟨"L",.add "F" (if high then 0 else 1),[("mirrorBit",2)]⟩

def restrictMask (high : Bool) : Node :=
  .loop "c" "F" (.select (cell "Dg") (marker high)
    (cell (if high then "Dg" else "R")) (cell (if high then "R" else "Dg")))

def round (high : Bool) : Node := .seq [
  BitPlanes.generate "H" "F" target,
  .seq [scanTo "Dg" (.digit "Q" top), scanTo "Q" (.add "Q" "Q")],
  restrictMask high,
  route target]

def sweep (high : Bool) : Node := .seq [
  BitPlanes.Stream.init "F",
  .loop "mirrorBit" rows (round high)]

def node : Node := .seq [ShiftScan.setup rows, sweep false, sweep true, sweep false]

end MirrorScan

namespace FoldScan
open Sweep (scanTo)

def beta : Size := .add "split" 2

def column : Size := beta + "parity"

def rows : Size := beta + 1

def rowBit (level : Size) : Size := column + 2 + level

def ahead (b : Size) := cell "X" "c" (.pow2 b)

def neighbors (b : Size) : Node := .seq [
  .copy (ptr "B" (.pow2 b)) (ptr "X") "F",
  .loop "c" "F" (.select (cell "B") (cell "H") (cell "B") (ahead b))]

def update : BitStage.Mode → Sweep.LaneOp
  | .route => .choose "Dg" "B" "X"
  | .plus => .add "X" "B"
  | .minus => .sub "X" "B"

def stage (op : BitStage.Mode) (b : Size) : Node := .seq [
  BitPlanes.generate "H" "F" b, neighbors b, scanTo "X" (update op)]

def clearBorrow : Node := .loop "c" "F"
  (.select (cell "Dg") (cell "H") (ptr "H") (cell "Dg"))

def round : Node := .seq [stage .route (rowBit "level"), clearBorrow]

def rotate : Node := .seq [
  BitPlanes.generate "Dg" "F" column,
  .loop "level" rows round]

def scale : Node := .loop "level" rows (scanTo "X" (.half "X"))

def node : Node := .seq [
  stage .minus (column + 1),
  rotate,
  stage .plus column,
  stage .minus (rowBit beta),
  scale]

end FoldScan

namespace CloseScan

def beta : Size := .add "split" 2

def col : Size := .add beta "parity"

def limit : Size := .add (.add col beta) 3

/-- Build a step at μ+l+3 in L and punch three holes in the low R
ones of the second table. Only O(R) words are initialized. -/
def seed : Node := .seq [
  sub (ptr "R") (ptr "U") (ptr "U"),
  .loop "c" "lgF" (.seq [
    .copy (cell "L") (ptr "R") 1,
    .copy (cell "R" "c" 1) (ptr "U") 1]),
  .copy (ptr "L" limit) (ptr "R" 1) "lgF",
  .copy (ptr "R" (col+1)) (ptr "R") 1,
  .copy (ptr "R" (col+2)) (ptr "R") 1,
  .copy (ptr "R" limit) (ptr "R") 1]

def flag (off : Size) := cell "L" "moveBit" off

def keep := cell "R" "moveBit" 1

def pick (yes no : Ref) (off : Size) : Node :=
  .select (ptr "Dg") (flag off) yes no

def choose : Node := .seq [
  pick (cell "A") (cell "J") 0,
  pick (ptr "Dg") (cell "H") (beta + 3),
  .select (ptr "Dg") keep (ptr "Dg") (ptr "R")]

def ahead := cell "X" "c" BitStage.offset

def lane : Node := .seq [
  choose,
  sub (ptr "Dg") (ptr "Dg") (cell "H"),
  .select (ptr "B") (cell "H") (cell "wrap") ahead,
  .select (cell "X") (ptr "Dg") (ptr "B") (cell "X")]

def route : Node := .seq [
  .copy (ptr "wrap" BitStage.offset) (ptr "X") "F",
  .loop "c" "F" lane]

def delay : Node := .seq [
  .copy (ptr "A") (ptr "J") "F",
  .copy (ptr "J") (ptr "V") "F",
  .copy (ptr "V") (ptr "H") "F"]

def round : Node := .seq [BitPlanes.generate "H" "F" "moveBit",route,delay]

def node : Node := .seq [seed, .loop "moveBit" "lgF" round]

end CloseScan

namespace Sweep
open Router

def pass (inv : Bool) : Node := .seq (
  [MirrorScan.node,MergeScan.node] ++ if inv then [] else [NegateScan.node])

def forward : Node := .seq [toFrequency,pass false,toChild]

def inverse : Node := .seq [fromChild,pass true,FoldScan.node,CloseScan.node]

end Sweep

namespace RangeMirror
open Sweep (scanTo)

def middle (high : Bool) : Ref :=
  ⟨"L", .add "F" (if high then 0 else 1), [("mirrorBit",2)]⟩

def lower (H : Size) : Ref := cell "L" "mirrorBit" (.add "F" H)

/-- B is free after generating the direction plane. -/
def flag (high : Bool) (H : Size) : Node :=
  .select (ptr "B") (middle high) (if high then lower H else ptr "R")
    (if high then ptr "R" else lower H)

def restrictMask : Node :=
  .loop "c" "F" (.select (cell "Dg") (ptr "B") (cell "Dg") (ptr "B"))

def digits (top : Size) : Node :=
  .seq [scanTo "Q" (.add "Q" "Q"), scanTo "Dg" (.digit "Q" top)]

def round (high : Bool) (L H : Size) : Node := .seq [
  BitPlanes.generate "H" "F" "mirrorBit", digits (L+H),
  flag high H, restrictMask, MirrorScan.route "mirrorBit"]

def sweep (high : Bool) (L H : Size) : Node := .seq [
  BitPlanes.Stream.init "F", .loop "mirrorBit" H (round high L H)]

def node (L H : Size) : Node := .seq [
  ShiftScan.setup (L+H), sweep false L H, sweep true L H, sweep false L H]

end RangeMirror

namespace GapRotate.Driver
open Sweep.Router (lowBits pad)

/-- The only three intervals needed before the merges. -/
structure Intervals where
  batches : Node
  restore : Node
  rows : Node

/-- Instantiate with an interval implementation taking exclusive endpoints. -/
def intervals (code : Size → Size → Node) : Intervals :=
  ⟨code Sweep.candidateSize "lgF", code (Sweep.candidateSize+3) "lgF",
    code lowBits (Sweep.candidateSize+3)⟩

def frontNode (q : Intervals) : Node := .seq [
  q.batches, q.restore, q.rows,
  pad lowBits false, pad (lowBits+1) false, pad (lowBits+2) false]

end GapRotate.Driver

namespace AdaptiveMarks

def tick (z : String) : Node := .seq [
  sub (ptr "tmp") (ptr "tmp") (ptr "U"),
  .select (cell z "mark" (.add "F" 1)) (ptr "tmp") (cell z "mark" "F") (ptr "U")]

def paint (z src : String) : Node := .seq [
  .copy (ptr "tmp") (ptr src) 1,
  sub (ptr z "F") (ptr "U") (ptr "U"),
  .loop "mark" (.add (.mul 2 "lgF") 1) (tick z)]

/-- Recover n, w and w+n in period, mid and block. The half is
applied only after subtracting the low bit. -/
def decode : Node := .seq [
  low (ptr "mid") (ptr "spread"),
  sub (ptr "period") (ptr "spread") (ptr "mid"),
  half (ptr "period") (ptr "period"),
  add (ptr "period") (ptr "period") (ptr "U"),
  add (ptr "mid") (ptr "mid") (ptr "period"),
  add (ptr "mid") (ptr "mid") (ptr "U"),
  add (ptr "block") (ptr "mid") (ptr "period")]

def node : Node := .seq [decode,paint "L" "mid",paint "J" "block"]

/-- Supply a separate unary height cutoff for clients with a logical level loop. -/
def angles := paint "O" "period"

end AdaptiveMarks

namespace AdaptiveShift
open Sweep (scanTo)

/-- The word immediately past the extended marker is still below 3F. -/
def latch := ptr "L" (.add (.add "F" "F") "lgF")

def checkHeight (H : Size) : Node := .seq [
  .copy latch (ptr "R") 1,
  .loop "sample" H (.copy latch (cell "L" "sample" "F") 1)]

def setup (H : Size) : Node := .seq [
  scanTo "L" .unit,
  scanTo "R" (.sub "L" "L"),
  .copy (ptr "L" (.add "F" "lgF")) (ptr "L") "F",
  checkHeight H]

def permit : Node := .seq [
  .select (ptr "B") latch (ptr "U") (cell "L" "moveBit" "F"),
  sub (ptr "B") (ptr "U") (ptr "B")]

def restrictMask : Node :=
  .loop "c" "F" (.select (cell "Dg") (ptr "B") (cell "Dg") (ptr "B"))

def round (H : Size) : Node := .seq [
  ShiftScan.controls H, permit, restrictMask, MirrorScan.route "moveBit"]

def node (H : Size) : Node := .seq [setup H, .loop "moveBit" "lgF" (round H)]

/-- The FFT level counter supplies the height. The exponent, width and
parity are absent from the circuit's size parameters. -/
def height : Size := .add "level" 1

/-- Finish a butterfly after its even and odd broadcasts. The marker
survives for the next level and the even broadcast remains in Y. -/
def finish : Node := .seq [node height,scanTo "X" (.add "Y" "X")]

end AdaptiveShift

namespace OrderedBack
open Sweep (constant stageCopy candidateSize commit)

/-- Increasing indices ensure the next word has not yet been overwritten. -/
def shift : Node := .loop "stackIndex" "e" (.select (cell "spread" "stackIndex")
  (ptr "tmp") (cell "spread" "stackIndex") (cell "spread" "stackIndex" 1))

/-- The sentinel cannot match either three or any inverse candidate. -/
def takeIf (value : Size) : Node := .seq [constant "tmp" value,
  sub (ptr "tmp") (ptr "tmp") (ptr "spread"),shift]

/-- Use the same difference for moving the stack and committing the result.
The order matters because the supplied level may freely overwrite tmp. -/
def visit (op : Node) : Node := .seq [
  stageCopy false,op,takeIf candidateSize,commit false]

def walk (op : Node) : Node :=
  .loop "split" "choices" (.loop "parity" 2 (visit op))

end OrderedBack

namespace FrontRanges
open GapRotate.Driver (Intervals intervals)

def q : Intervals := intervals RangeMirror.node

def node : Node := GapRotate.Driver.frontNode q

end FrontRanges

namespace PostRanges
open Sweep.Router (lowBits)

def outer := RangeMirror.node (lowBits+1) "lgF"

def inner := RangeMirror.node (lowBits+3) "lgF"

def toChild : Node := .seq [Sweep.Router.minus, Sweep.Router.flip, inner, outer]

def node : Node := .seq [NegateScan.node, toChild]

end PostRanges

namespace FloatingPair

def offset : Size := .pow2 "I"

/-- H and V are single words. V is reused after committing the even lane. -/
def lane : Node := .seq [
  .call ⟨WideDigit,WideDigit.tm⟩ ["K",1,"I"] [ptr "B"] [ptr "H"],
  .select (ptr "V") (ptr "H") (cell "A") (cell "Q"),
  .select (cell "Y") (ptr "tmp") (cell "Y") (ptr "V"),
  .select (ptr "V") (ptr "H") (cell "Q") (cell "Q" "c" offset),
  .select (cell "X") (ptr "tmp") (cell "X") (ptr "V"),
  add (ptr "B") (ptr "B") (ptr "U")]

def step : Node := .seq [
  .copy (ptr "A" offset) (ptr "Q") "F",
  sub (ptr "B") (ptr "U") (ptr "U"),
  .loop "c" "F" lane,
  sub (ptr "tmp") (ptr "tmp") (ptr "U")]

def node : Node := .seq [
  Sweep.transfer "Q" "X",
  Sweep.constant "tmp" "level",
  add (ptr "tmp") (ptr "tmp") (ptr "mid"),
  .loop "I" "lgF" step]

end FloatingPair

namespace FloatingMerge
open Sweep (transfer)

def restore : Node := .loop "c" "F"
  (.select (cell "X") (cell "O" "level" "F") (cell "Z") (cell "X"))

def round (pair : Node) : Node :=
  .seq [transfer "Z" "X", pair, AdaptiveShift.finish, restore]

def loop (pair : Node) : Node := .loop "level" "lgF" (round pair)

def node (pair : Node) : Node := .seq [AdaptiveMarks.node, AdaptiveMarks.angles, loop pair]

end FloatingMerge

namespace Floating
open Sweep (channel stageCopy constant)

def saveCell (side : Bool) : Node :=
  .select (cell (channel side)) (ptr "tmp") (cell "X") (cell (channel side))

def save (side : Bool) : Node := .loop "c" "F" (saveCell side)

def adapt (side : Bool) (op : Node) : Node := .seq [
  stageCopy side,op,constant "tmp" 3,
  sub (ptr "tmp") (ptr "tmp") (ptr "spread"),save side]

end Floating

namespace Floating
open Sweep (walk)

def step (side : Bool) (op : Node) : Node := .seq [
  walk side FrontRanges.node,adapt side op,walk side PostRanges.node]

end Floating

namespace Floating
open Sweep (constant push pop middle)
open OrderedBack (takeIf)

def ticks : Size := .clog2 "e"

def climb (op : Node) : Node := .seq [step false op,step true op,push]

def rise (op : Node) : Node := .seq [
  constant "spread" "e", .loop "rise" ticks (climb op)]

def prepare : Node := .seq [pop,.copy (ptr "spread" ticks) (ptr "U") 1,
  .loop "trim" ticks (takeIf 3)]

def fall (op : Node) : Node := .seq [prepare,OrderedBack.walk op]

def both (fwd rev : Node) : Node := .seq [rise fwd,middle,fall rev]

end Floating

namespace Sweep

def adaptive : Node := FloatingMerge.node FloatingPair.node

def product : Node := Floating.both adaptive inverse

end Sweep

namespace Sweep

def copyRing (dst src : String) : Node := .copy (ptr dst) (ptr src) "N"

def core : Node := .seq [
  copyRing "input" "PX",.copy (ptr "part") (ptr "PX" "N") "N",product,copyRing "PZ" "input"]

end Sweep

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
