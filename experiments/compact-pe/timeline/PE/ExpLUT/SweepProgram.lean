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

namespace AdaptiveShift

/-- Decrement L[0] from w and latch the first zero in B. The L writes
start at F, so they never touch the countdown. -/
def markStep : Node := .seq [
  .select (ptr "B") (ptr "L") (ptr "B") (ptr "U"),
  .copy (cell "L" "pos" "F") (ptr "B") 1,
  sub (ptr "L") (ptr "L") (ptr "U")]

def markWord : Node := .seq [
  sub (ptr "B") (ptr "U") (ptr "U"),
  .loop "pos" "lgF" markStep]

end AdaptiveShift

namespace Timeline

def ticks : Size := .add "e" (.mul 2 (.clog2 "e"))

end Timeline

namespace Timeline

def record (z a b : String) : Node := .seq [
  .copy (ptr z (.add "F" 1)) (ptr z "F") "F",
  .copy (ptr z "F") (ptr b) 1,
  .copy (cell z "epoch") (ptr a) 1]

end Timeline

namespace Timeline
open Sweep (constant)

def inspect : Node := .seq [
  AdaptiveMarks.decode,
  sub (ptr "mid") (ptr "mid") (ptr "U"),
  add (ptr "block") (ptr "pos") (ptr "U"),
  sub (ptr "tmp") (ptr "period") (ptr "block")]

def update : Node := .seq [
  .select (ptr "spread") (ptr "tmp") (ptr "spread") (ptr "mid"),
  .select (ptr "pos") (ptr "tmp") (ptr "block") (ptr "tmp")]

def row : Node := .seq [inspect,record "tail" "spread" "spread",record "other" "pos" "tmp",update]

def generate : Node := .seq [
  constant "spread" "e",constant "pos" 0,.loop "epoch" ticks row]

end Timeline

namespace Timeline

def mux (dst flag yes no : String) : Node :=
  .loop "c" "F" (.select (cell dst) (ptr flag) (cell yes) (cell no))

end Timeline

namespace WordPair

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
  .copy (ptr "tmp") (ptr "pos") 1,
  add (ptr "tmp") (ptr "tmp") (ptr "mid"),
  .loop "I" "lgF" step]

end WordPair

namespace WordShift
open Sweep (scanTo)

def grow : Node := .seq [
  add (ptr "B") (ptr "B") (ptr "B"),
  add (ptr "H") (ptr "B") (ptr "B"),
  .select (ptr "B") (cell "L" "scaleBit" "F") (ptr "H") (ptr "B")]

def scale : Node := .seq [
  .copy (ptr "L") (ptr "period") 1, AdaptiveShift.markWord,
  .copy (ptr "B") (ptr "U") 1, .loop "scaleBit" "lgF" grow,
  add (ptr "B") (ptr "B") (ptr "U")]

def addresses : Node := .seq [
  scale, sub (ptr "Q") (ptr "U") (ptr "U"),
  .loop "c" "F" (add (cell "Q" "c" 1) (cell "Q") (ptr "B"))]

/-- Store the stop marker immediately after the packed prefix. L can
then be reused for the start marker, even when w-h is zero. -/
def saveWidth : Node := .seq [
  .copy (ptr "L") (ptr "mid") 1, AdaptiveShift.markWord,
  .copy (ptr "Q" "F") (ptr "L" "F") "lgF"]

def setup : Node := .seq [
  addresses,
  saveWidth,
  sub (ptr "L") (ptr "mid") (ptr "period"),
  AdaptiveShift.markWord,
  scanTo "R" .unit]

def digits : Node := .seq [
  scanTo "H" (.digit "Q" "moveBit"),
  scanTo "direct" (.digit "Q" (2*"lgF"+"moveBit")),
  sub (ptr "B") (cell "L" "moveBit" "F") (cell "Q" "moveBit" "F")]

/-- R holds the complement of the borrow. Equality with the row bit
signals a toggle. Q[0] supplies zero even when all scratch started dirty. -/
def enable : Node := .loop "c" "F"
  (.select (cell "Dg") (cell "Dg") (ptr "Q") (ptr "B"))

def controls : Node := .seq [
  digits,scanTo "Dg" (.sub "direct" "R"),enable,scanTo "R" (.choose "Dg" "H" "R")]

def round : Node := .seq [controls,MirrorScan.route "moveBit"]

def node : Node := .seq [setup,.loop "moveBit" "lgF" round]

end WordShift

namespace WordMirror
open RangeMirror (middle)

def top : Size := .mul 3 "lgF"

def tick : Node := .seq [
  .select (ptr "B") (cell "L" "mark" "F") (ptr "R") (cell "L" "mark" "F"),
  add (ptr "R") (ptr "R") (ptr "B"),
  AdaptiveMarks.tick "L"]

def center : Node := .seq [
  add (ptr "tmp") (ptr "mid") (ptr "period"),
  sub (ptr "L" "F") (ptr "U") (ptr "U"),
  .copy (ptr "R") (ptr "U") 1,
  .loop "mark" top tick]

def setup : Node := .seq [
  AdaptiveMarks.paint "J" "mid", AdaptiveMarks.paint "O" "period", center]

/-- Subtract nested unary thresholds. The upper half begins at ceil((l+h)/2)
and the lower half ends just before floor((l+h)/2). -/
def enable (high : Bool) : Node :=
  if high then sub (ptr "B") (middle true) (cell "O" "mirrorBit" "F")
  else sub (ptr "tmp") (cell "J" "mirrorBit" "F") (middle false)

def flags (both : Bool) : Node :=
  if both then .seq [enable false,enable true,add (ptr "tmp") (ptr "tmp") (ptr "B")]
  else enable false

def prepare (both : Bool) : Node := .seq [
  add (ptr "Q") (ptr "Q") (ptr "Q"), flags both,
  .select (ptr "tmp") (ptr "tmp") (ptr "Q") (ptr "tmp"),
  add (ptr "tmp") (ptr "tmp") (ptr "U")]

def ahead := cell "X" "c" (.pow2 "mirrorBit")

def lane : Node := .seq [
  .call ⟨WideDigit,WideDigit.tm⟩ ["K",1,top] [ptr "B"] [ptr "Dg"],
  .call ⟨WideDigit,WideDigit.tm⟩ ["K",1,"mirrorBit"] [ptr "B"] [ptr "H"],
  .select (ptr "H") (ptr "H") (cell "wrap") ahead,
  .select (cell "X") (ptr "Dg") (ptr "H") (cell "X"),
  add (ptr "B") (ptr "B") (ptr "tmp")]

def route : Node := .seq [
  .copy (ptr "wrap" (.pow2 "mirrorBit")) (ptr "X") "F",
  sub (ptr "B") (ptr "U") (ptr "U"), .loop "c" "F" lane]

def round (both : Bool) : Node := .seq [prepare both, route]

def sweep (both : Bool) : Node := .seq [
  .copy (ptr "Q") (ptr "R") 1, .loop "mirrorBit" "lgF" (round both)]

def node : Node := .seq [setup, sweep true, sweep false]

end WordMirror

namespace WordWire
open Sweep (transfer constant)
open Timeline (mux)

inductive Action where
  | pad (b : Bool)
  | gate (op : BitStage.Mode)

def action (δ : Size) : Action → Node
  | .pad b => Sweep.Router.pad δ b
  | .gate op => Sweep.Router.wire δ none op

def trial (op : Action) : Node := .seq [
  transfer "high" "X",action "probe" op,constant "tmp" "probe",
  sub (ptr "tmp") (ptr "tmp") (ptr "mid"),mux "X" "tmp" "high" "X"]

def node (op : Action) : Node := .loop "probe" "lgF" (trial op)

end WordWire

namespace WordButterfly
open Sweep (scanTo)

def node : Node := .seq [AdaptiveMarks.decode,WordPair.node,
  add (ptr "period") (ptr "pos") (ptr "U"),WordShift.node,scanTo "X" (.add "Y" "X")]

end WordButterfly

namespace WordAxis
open Sweep (constant)

inductive Start where
  | low | flag | pitch | next | exponent | grid

inductive Stop where
  | endGrid | endArena

def start : Start → Node
  | .low => .seq [sub (ptr "mid") (ptr "mid") (ptr "U"),
                   sub (ptr "mid") (ptr "mid") (ptr "U")]
  | .flag => sub (ptr "mid") (ptr "mid") (ptr "U")
  | .pitch => .seq []
  | .next => add (ptr "mid") (ptr "mid") (ptr "U")
  | .exponent => .copy (ptr "mid") (ptr "spread") 1
  | .grid => .copy (ptr "mid") (ptr "block") 1

def stop : Stop → Node
  | .endGrid => .copy (ptr "period") (ptr "block") 1
  | .endArena => constant "period" "lgF"

def position (l : Start) (u : Stop) : Node := .seq [AdaptiveMarks.decode,start l, stop u]

end WordAxis

namespace WordLayout
open WordAxis (Start Stop position)

def reflect (l : Start) (u : Stop) : Node := .seq [position l u,WordMirror.node]

def wire (l : Start) (op : WordWire.Action) : Node :=
  .seq [position l .endGrid,WordWire.node op]

def front : Node := .seq [
  reflect .exponent .endArena,
  reflect .grid .endArena,
  reflect .low .endGrid,
  wire .low (.pad false),
  wire .flag (.pad false),
  wire .pitch (.pad false)]

def inject : Node := .seq [
  reflect .flag .endArena,
  reflect .next .endArena,
  wire .pitch (.gate .route),
  wire .flag (.pad false),
  wire .pitch (.pad true),
  reflect .pitch .endGrid]

def shrink : Node := .seq [
  wire .flag (.gate .minus),
  wire .pitch (.gate .route),
  reflect .next .endArena,
  reflect .flag .endArena]

def beginNode (inv : Bool) : Node := if inv then inject else front

end WordLayout

namespace Timeline

def pick (inv : Bool) (dst src : String) : Node :=
  .copy (ptr dst) (cell src "epoch" (if inv then "F" else 0)) 1

def fetch (inv : Bool) : Node := .seq [
  pick inv "spread" "tail",pick inv "pos" "other"]

end Timeline

namespace Timeline
open Sweep (transfer channel)

def startData (inv side : Bool) : Node := .seq [
  transfer "X" (channel side),WordLayout.beginNode inv,
  mux "X" "pos" (channel side) "X"]

def openRow (inv side : Bool) : Node := .seq [
  startData inv side,WordButterfly.node,transfer "outside" "X"]

def chooseLast : Node := .seq [inspect,mux "X" "tmp" "outside" "X"]

end Timeline

namespace Timeline
open Sweep (constant channel)

def release (side : Bool) : Node := .seq [
  constant "tmp" 3,sub (ptr "tmp") (ptr "spread") (ptr "tmp"),
  mux (channel side) "tmp" "X" (channel side)]

def roundNode (inv side : Bool) (op : Node) : Node := .seq [
  fetch inv,openRow inv side,op,chooseLast,release side]

end Timeline

namespace WordFold
open Sweep (scanTo)
open Timeline (mux)

/-- Subtract R from itself before the window, or subtract zero inside it.
The temporary B is free until the next direction plane is generated. -/
def tick : Node := .seq [
  .select (ptr "tmp") (ptr "L") (ptr "R") (ptr "L"),
  sub (ptr "tmp") (ptr "R") (ptr "tmp"),
  sub (ptr "B") (ptr "L") (ptr "U"),
  .select (ptr "L") (ptr "L") (ptr "B") (ptr "L"),
  sub (ptr "B") (ptr "R") (ptr "U"),
  .select (ptr "R") (ptr "tmp") (ptr "B") (ptr "R")]

def window (body : Node) : Node := .loop "foldBit" "lgF" (.seq [tick,body])

def probe : Node := .seq [
  BitPlanes.generate "H" "F" "foldBit", FoldScan.neighbors "foldBit"]

def capture : Node := .seq [probe,mux "Dg" "tmp" "B" "Dg"]

def clear : Node :=
  .loop "c" "F" (.select (cell "B") (cell "H") (ptr "H") (cell "Dg"))

/-- When the gate is off, Dg takes the preceding direction plane from Z.
Thus after bit μ+1 the borrow is exactly bit μ. Once the window closes,
the borrow is dead. B can be overwritten after reading each neighbor. -/
def turn : Node := .seq [
  probe,.seq [scanTo "B" (.choose "Dg" "B" "X"),mux "X" "tmp" "B" "X"],
  clear,mux "Dg" "tmp" "B" "Z",
  Sweep.transfer "Z" "H"]

def halve : Node := .seq [scanTo "B" (.half "X"),mux "X" "tmp" "B" "X"]

def col : Node := .copy (ptr "L") (ptr "mid") 1

def nextCol := add (ptr "L") (ptr "mid") (ptr "U")

def rowStart : Node := .seq [nextCol,add (ptr "L") (ptr "L") (ptr "U")]

def rowEnd : Node := .seq [rowStart,add (ptr "L") (ptr "L") (ptr "period")]

def one : Node := .copy (ptr "R") (ptr "U") 1

def rows := add (ptr "R") (ptr "period") (ptr "U")

def pairOp : BitStage.Mode → Sweep.LaneOp
  | .plus => .add "X" "Dg"
  | .minus => .sub "X" "Dg"
  | .route => .copy "Dg"

def band (start len body : Node) : Node := .seq [start,len,window body]

def pair (op : BitStage.Mode) (start : Node) : Node :=
  .seq [band start one capture,scanTo "X" (pairOp op)]

def rotate : Node := band rowStart rows turn

def scale : Node := band (sub (ptr "L") (ptr "U") (ptr "U")) rows halve

def node : Node := .seq [
  pair .minus nextCol,rotate,
  pair .plus col,pair .minus rowEnd,scale]

end WordFold

namespace WordClose
open CloseScan (ahead delay)

def mark (z : String) (n : ℕ := 0) := cell z "moveBit" (.add "F" (.const n))

def keep := cell "R" "moveBit"

def zero := ptr "L" "F"

def tick : Node := .seq [
  .select (mark "L" 2) (ptr "B") (mark "L" 1) (ptr "U"),
  .select (mark "R" 1) (ptr "Dg") (mark "R") (ptr "U"),
  .select (ptr "H") (mark "L" 2) (mark "L") (ptr "U"),
  .select keep (ptr "Dg") (ptr "H") zero,
  sub (ptr "B") (ptr "B") (ptr "U"),
  sub (ptr "Dg") (ptr "Dg") (ptr "U")]

def seed : Node := .seq [
  sub zero (ptr "U") (ptr "U"),
  .copy (ptr "L" (.add "F" 1)) zero 1,
  .copy (ptr "R" "F") zero 1,
  .copy (ptr "B") (ptr "mid") 1,
  add (ptr "Dg") (ptr "mid") (ptr "period"),
  add (ptr "Dg") (ptr "Dg") (ptr "U"),
  add (ptr "Dg") (ptr "Dg") (ptr "U"),
  .loop "moveBit" "lgF" tick]

def choose : Node := .seq [
  .select (ptr "Dg") (mark "R") (cell "A") (cell "J"),
  .select (ptr "Dg") (mark "L") (ptr "Dg") (cell "H"),
  .select (ptr "Dg") keep (ptr "Dg") (ptr "L" "F")]

def lane : Node := .seq [
  choose,
  sub (ptr "Dg") (ptr "Dg") (cell "H"),
  .select (ptr "B") (cell "H") (cell "wrap") ahead,
  .select (cell "X") (ptr "Dg") (ptr "B") (cell "X")]

def route : Node := .seq [
  .copy (ptr "wrap" BitStage.offset) (ptr "X") "F",
  .loop "c" "F" lane]

def round : Node := .seq [BitPlanes.generate "H" "F" "moveBit",route,delay]

def node : Node := .seq [seed, .loop "moveBit" "lgF" round]

end WordClose

namespace Timeline

def splitWords : Node := .seq [AdaptiveMarks.decode,WordAxis.start .low,
  sub (ptr "period") (ptr "period") (ptr "U")]

def closeReverse : Node := .seq [splitWords,WordFold.node,WordClose.node]

end Timeline

namespace Timeline

def sweep (inv side : Bool) (op : Node) : Node := .loop "epoch" ticks (roundNode inv side op)

end Timeline

namespace Timeline

def both (op : Node) : Node := .seq [
  generate,sweep false false op,sweep false true op,Sweep.middle,sweep true false closeReverse]

end Timeline

namespace WordNegate

/-- The countdown words may wrap. Only their zero tests are used. -/
def tick : Node := .seq [
  .select (ptr "tmp") (ptr "L") (ptr "tmp") (ptr "U"),
  .select (ptr "tmp") (ptr "R") (ptr "tmp") (ptr "R"),
  sub (ptr "L") (ptr "L") (ptr "U"),
  sub (ptr "R") (ptr "R") (ptr "U")]

def offset : Size := .pow2 "negBit"

def ahead := cell "wrap" "c" (offset + offset)

def lane : Node := .seq [
  .call ⟨WideDigit,WideDigit.tm⟩ ["K",1,"negBit"] [cell "B"] [ptr "H"],
  .select (ptr "V") (ptr "H") (cell "wrap") ahead,
  .select (cell "X") (cell "Dg") (ptr "V") (cell "X"),
  .select (ptr "V") (ptr "H") (ptr "H") (cell "Dg"),
  .select (cell "Dg") (ptr "tmp") (ptr "V") (ptr "tmp")]

def sweep : Node := .seq [
  .copy (ptr "wrap" offset) (ptr "X") "F",
  .loop "c" "F" lane]

def seedLane : Node := .seq [
  .copy (cell "B") (ptr "V") 1,
  .copy (cell "Dg") (ptr "tmp") 1,
  add (ptr "V") (ptr "V") (ptr "U")]

def seed : Node := .seq [
  .copy (ptr "L") (ptr "mid") 1,
  add (ptr "R") (ptr "mid") (ptr "period"),
  sub (ptr "R") (ptr "R") (ptr "U"),
  sub (ptr "tmp") (ptr "U") (ptr "U"),
  .copy (ptr "V") (ptr "tmp") 1,
  .loop "c" "F" seedLane]

def node : Node := .seq [seed,.loop "negBit" "lgF" (.seq [tick,sweep])]

end WordNegate

namespace Timeline

def closeForward (op : Node) : Node := .seq [AdaptiveMarks.decode,op,WordLayout.shrink]

end Timeline

namespace Sweep

def product : Node := Timeline.both (Timeline.closeForward WordNegate.node)

end Sweep

namespace Sweep

def copyRing (dst src : String) : Node := .copy (ptr dst) (ptr src) "N"

def core : Node := .seq [
  copyRing "input" "PX",.copy (ptr "part") (ptr "PX" "N") "N",product,copyRing "PZ" "input"]

end Sweep

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
