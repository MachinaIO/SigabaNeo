import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterModel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhiteDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionFirst
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefillDefs

/-! # Layouts of the four binary64 filters -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open Lachesis.Float

set_option maxRecDepth 32000
set_option maxHeartbeats 6100000


inductive Site where
  | white | gadget | first | refill

namespace Site

def kernel : Site → KDecoded
  | .white => white_kernel
  | .gadget => gadget_kernel
  | .first => decision_first_kernel
  | .refill => decision_refill_kernel

/-- The first ALU operation of the Taylor polynomial. -/
def pc : Site → ℕ
  | .white => 117
  | .gadget => 730
  | .first => 1118
  | .refill => 1689

def base : Site → ℕ
  | .white => 113
  | .gadget => 616
  | .first => 936
  | .refill => 1367

def firstPc : Site → ℕ
  | .white => 110
  | .gadget => 722
  | .first => 1112
  | .refill => 1683

def stop : Site → ℕ
  | .white => 203
  | .gadget => 816
  | .first => 1200
  | .refill => 1771

def lo : Site → ℕ
  | .white => 107
  | .gadget => 608
  | .first => 923
  | .refill => 1355

def hi : Site → ℕ
  | .white => 108
  | .gadget => 610
  | .first => 929
  | .refill => 1361

def bound : Site → ℕ
  | .white => 85
  | .gadget => 611
  | .first => 933
  | .refill => 1364

def flag : Site → ℕ
  | .white => 85
  | .gadget => 614
  | .first => 934
  | .refill => 1365

def index (a : Site) (b : ℕ) :=
  match a with
  | .white | .gadget => b
  | .first | .refill => 0

def carry (a : Site) (b v : ℕ) (p : PrefixBits) : Bindings :=
  match a with
  | .white => [(86,b),(87,v),(88,p.val)]
  | .gadget => [(519,b),(520,v),(518,p.val)]
  | .first => [(932,p.val)]
  | .refill => [(1363,p.val)]

def regs (a : Site) (b v : ℕ) (p : PrefixBits) := (a.flag,0)::a.carry b v p

def start (a : Site) (l h b v : ℕ) (p : PrefixBits) := point a.firstPc
  ((a.lo,l)::(a.hi,h)::(match a with | .white => [(85,0)] | _ => []) ++ a.carry b v p)

def polynomial (a : Site) (l h b v : ℕ) (p : PrefixBits) := point a.pc
  ((a.lo,l)::(a.hi,h)::a.regs b v p)

def powers (a : Site) (l h b v : ℕ) (p : PrefixBits) := point (a.pc+42)
  ((a.base+37,(horn l h 5).1)::(a.base+41,(horn l h 5).2)::a.regs b v p)

def upper (a : Site) (l h b v : ℕ) (p : PrefixBits) := point (a.pc+56)
  ((a.base+37,(horn l h 5).1)::(a.base+55,(sq l h 14).2)::a.regs b v p)

def lower (a : Site) (l h b v : ℕ) (p : PrefixBits) := point (a.stop-22)
  ((a.base+37,(horn l h 5).1)::(match a with
    | .white | .gadget => [(a.base+59,cvt 64 (factor b))]
    | _ => []) ++ a.regs b v p)

def result (a : Site) (b v : ℕ) (p : PrefixBits) (o : Option Bool) :=
  point a.stop ((a.flag,code o)::a.carry b v p)

end Site

variable {T : Type} {P : Machine T} {t : T} {a : Site} {p : PrefixBits}
  {l h b v z : ℕ} {M N : Mem}


def At (a : Site) (P : Machine T) (t : T) := (P.env t).code = a.kernel.body

abbrev Step (a : Site) (P : Machine T) (t : T) (M N : Mem) :=
  Preserves P t a.bound blank blank M N

theorem keepBound (a : Site) (b : ℕ) (hb : b ≤ 16) : a.index b ≤ 16 := by
  cases a <;> first | exact hb | exact Nat.zero_le 16

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen
