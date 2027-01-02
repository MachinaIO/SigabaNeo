import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveSite
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientBitWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientSub
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientShift

/-! # Registers at each division and comparison boundary -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
set_option maxRecDepth 32000
set_option maxHeartbeats 7100000

variable {n m : ℕ} {a : Site} {t : Threads n m} {P : Machine (Threads n m)}
  {x y q i j k l : ℕ} {M N : Mem} {s z : Thread} {R W : Loc → Prop}

set_option exponentiation.threshold 1024


def numerator (a : Site) (x : ℕ) : Bindings :=
  (a.r 363,Fixed.word x 0)::(a.r 385,Fixed.word x 1)::(a.r 413,Fixed.word x 2)::
    (a.r 440,Fixed.word x 3)::(a.r 466,Fixed.word x 4)::(a.r 491,Fixed.word x 5)::
    (a.r 496,Fixed.word x 6)::(a.r 501,Fixed.word x 7)::(a.r 506,Fixed.word x 8)::
    (a.r 511,Fixed.word x 9)::(a.r 516,Fixed.word x 10)::(a.r 518,Fixed.word x 11)::[]

def divisor (a : Site) (d : ℕ) : Bindings :=
  (a.r 528,Fixed.word d 0)::(a.r 545,Fixed.word d 1)::(a.r 565,Fixed.word d 2)::
    (a.r 584,Fixed.word d 3)::(a.r 590,Fixed.word d 4)::(a.r 596,Fixed.word d 5)::
    (a.r 601,Fixed.word d 6)::(a.r 603,Fixed.word d 7)::(a.r 609,Fixed.word d 8)::
    (a.r 608,Fixed.word d 9)::(a.r 607,Fixed.word d 10)::(a.r 606,Fixed.word d 11)::[]

def pointers (a : Site) : Bindings :=
  [(a.r 519,atWord a 0),(a.r 520,atWord a 18),(a.r 521,atWord a 30),(a.r 522,atWord a 38)]

def normalized (a : Site) (y : ℕ) : Bindings :=
  (a.r 866,Fixed.word y 0)::(a.r 865,Fixed.word y 1)::(a.r 862,Fixed.word y 2)::
    (a.r 859,Fixed.word y 3)::(a.r 856,Fixed.word y 4)::(a.r 853,Fixed.word y 5)::
    (a.r 850,Fixed.word y 6)::(a.r 847,Fixed.word y 7)::(a.r 844,Fixed.word y 8)::
    (a.r 841,Fixed.word y 9)::(a.r 838,Fixed.word y 10)::(a.r 835,Fixed.word y 11)::pointers a

def expanded (a : Site) (y : ℕ) : Bindings :=
  (a.r 877,Fixed.word y 0)::(a.r 878,Fixed.word y 1)::(a.r 879,Fixed.word y 2)::
    (a.r 880,Fixed.word y 3)::(a.r 881,Fixed.word y 4)::(a.r 882,Fixed.word y 5)::
    (a.r 883,Fixed.word y 6)::(a.r 884,Fixed.word y 7)::(a.r 885,Fixed.word y 8)::
    (a.r 886,Fixed.word y 9)::(a.r 887,Fixed.word y 10)::(a.r 888,Fixed.word y 11)::pointers a

def before (a : Site) (x y : ℕ) := point (a.pc 893) (numerator a x ++ normalized a y)

def loopAt (a : Site) (x y i : ℕ) := point (a.pc 920) ((a.r 889,i)::numerator a x ++ expanded a y)

def shifted (a : Site) (x y i : ℕ) (pc : ℕ) :=
  point (a.pc pc) ((a.r 890,i)::numerator a x ++ expanded a y)

def finish (a : Site) := point (a.pc 1069) (pointers a)

def quotient (a : Site) (q : ℕ) := point (a.pc 1087)
  ((a.r 990,Fixed.word q 0)::(a.r 989,Fixed.word q 1)::(a.r 988,Fixed.word q 2)::
    (a.r 987,Fixed.word q 3)::(a.r 986,Fixed.word q 4)::(a.r 985,Fixed.word q 5)::
    (a.r 984,Fixed.word q 6)::(a.r 983,Fixed.word q 7)::[(a.r 522,atWord a 38)])

abbrev Step (a : Site) (P : Machine (Threads n m)) (t : Threads n m) (R W : Loc → Prop)
    (M N : Mem) (v z : Thread) := Preserves P t (a.r 363) R W M N v z

def num (a : Site) (t : Threads n m) := writes a t 0 12
def den (a : Site) (t : Threads n m) := writes a t 18 12
def acc (a : Site) (t : Threads n m) := writes a t 30 8

def inputs (a : Site) (t : Threads n m) (l : Loc) :=
  num a t l ∨ den a t l ∨ acc a t l

def changes (a : Site) (t : Threads n m) (l : Loc) :=
  num a t l ∨ acc a t l

structure Registers (a : Site) (t : Threads n m) (M : Mem) (x y q : ℕ) : Prop where
  rem : has a t 0 12 x M
  divisor : has a t 18 12 y M
  bits : has a t 30 8 q M


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve
