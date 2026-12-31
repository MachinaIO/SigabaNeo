import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WideSegment
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WideEstimate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WideDifference
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeRawMatrixMul

/-!
# Register allocation of the three live wide-division loops
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- The two Shoup quotients and the final matrix residue. The latter
does not keep the preceding quotient digit. -/
inductive Site
  | power | scale | matrix
  deriving DecidableEq

structure Window where
  d : UInt64
  k : UInt64
  pos : UInt64
  prev : UInt64
  e : UInt64
  f : UInt64

namespace Site

def pick {α : Type} (s : Site) (x y z : α) : α :=
  match s with | .power => x | .scale => y | .matrix => z

def code (s : Site) : List PInstr :=
  match s with
  | .matrix => raw_matrix_mul_kernel.body
  | _ => roots_kernel.body

/-- All registers read or written by a loop, including scratch registers. -/
def uses (s : Site) (r : ℕ) : Bool :=
  match s with
  | .power => r == 63 || (77 ≤ r && r ≤ 80) || r == 108 || (171 ≤ r && r ≤ 311)
  | .scale => r == 80 || r == 108 || r == 182 || r == 316 || r == 325 || r == 326 ||
      (393 ≤ r && r ≤ 532)
  | .matrix => r == 148 || r == 691 || (703 ≤ r && r ≤ 711) || (802 ≤ r && r ≤ 937)

def start (s : Site) := s.pick 203 520 1041
def multiply (s : Site) := s.pick 228 544 1064
def subtract (s : Site) := s.pick 252 568 1088
def test (s : Site) (last : Bool) := if last then s.pick 302 618 1138 else s.pick 276 592 1112
def next (s : Site) (last : Bool) := if last then s.pick 322 638 1158 else s.test true
def shift (s : Site) := s.pick 347 663 1183
def skip (s : Site) := s.pick 387 703 1223
def tail (s : Site) := s.pick 411 727 1246
def finish (s : Site) := s.pick 415 731 1250

def pred (s : Site) (last : Bool) := if last then s.pick 245 466 871 else s.pick 231 452 857

/-- The first quotient computation narrows the divisor before using it. -/
def divisor (s : Site) (d : UInt64) := s.pick (low32 d) d d

def control (s : Site) (w : Window) : SymRegs :=
  match s with
  | .power => [(63,0),(79,w.d),(80,0),(171,w.k),(172,w.pos),(175,w.e),(176,w.f)]
  | .scale => [(316,0),(182,w.d),(80,0),(393,w.k),(394,w.pos),(397,w.e),(398,w.f)]
  | .matrix => [(691,0),(703,97),(704,w.d),(705,0),(706,0),(802,w.k),(803,w.pos),
      (708,w.e),(707,w.f)]

def current (s : Site) (a b c : UInt64) : SymRegs :=
  [(s.pick 174 396 711,a),(s.pick 78 326 710,b),(s.pick 77 325 709,c)]

def initial (s : Site) (w : Window) (a b c : UInt64) : SymRegs :=
  s.current a b c ++
    (s.pick [(173,w.prev)] [(395,w.prev)] [] ++ s.control w)

def fixed (s : Site) (w : Window) (d : UInt64) : SymRegs :=
  s.pick [(177,w.prev),(182,d)] [(399,w.prev)] [] ++ s.control w

def qreg (s : Site) := s.pick 173 395 820

def trial (s : Site) (w : Window) (a b c q d : UInt64) : SymRegs :=
  (s.qreg,q) :: (s.current a b c ++ s.fixed w d)

def product (s : Site) (w : Window) (a b c q : UInt64) (p : UInt64 × UInt64 × UInt64) :
    SymRegs :=
  (s.pick 195 416 821,p.1) :: (s.pick 205 426 831,p.2.1) ::
  (s.pick 210 431 836,p.2.2) :: s.trial w a b c q w.d

def remRegs (s : Site) (w : Window) (q c lo hi : UInt64) : SymRegs :=
  (s.qreg,q) :: (s.pick 215 436 841,c) :: (s.pick 219 440 845,lo) ::
    (s.pick 223 444 849,hi) :: s.fixed w w.d

def diff (s : Site) (w : Window) (q : UInt64) (v : Diff) : SymRegs :=
  (s.pick 227 448 853,v.ok) :: s.remRegs w q v.next v.lower v.upper

def corrected (s : Site) (last : Bool) (w : Window) (q : UInt64) (v : Diff) :=
  if last then s.remRegs w q v.next v.lower v.upper else s.diff w q v

def zeros (s : Site) (w : Window) (q c r : UInt64) (p : UInt64 × UInt64 × UInt64) :
    SymRegs :=
  (s.pick 256 477 882,0) :: (s.pick 257 478 883,p.1) :: (s.pick 267 488 893,p.2.1) ::
    (s.pick 272 493 898,p.2.2) :: s.remRegs w q c r 0

def shifted (s : Site) (w : Window) (q f e c r : UInt64) : SymRegs :=
  (s.pick 256 477 882,0) :: (s.pick 277 498 903,f) :: (s.qreg,q) ::
    (s.current r c e ++ s.fixed w w.d)

def leave (s : Site) (w : Window) (q c r : UInt64) : SymRegs :=
  match s with
  | .power => [(177,w.prev),(173,q),(79,w.d),(80,0),(182,w.d)]
  | .scale => [(399,w.prev),(395,q)]
  | .matrix => [(703,97),(903,w.f),(709,w.e),(710,c),(711,r)]

end Site

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision
