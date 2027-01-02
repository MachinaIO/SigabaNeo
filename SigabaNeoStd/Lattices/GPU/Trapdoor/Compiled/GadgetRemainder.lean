import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetEstimate

/-! # The signed numerator minus divisor times the initial quotient -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape DoubleWord TripleWord

set_option maxRecDepth 65000
set_option maxHeartbeats 11500000


namespace Stage
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


def encoded (negative : Bool) (x : ℕ) :=
  if negative then (2^192-x)%2^192 else x

theorem encoded_lt (hx : x < 2^192) (s : Bool) : encoded s x < 2^192 := by
  unfold encoded
  split;exact Nat.mod_lt _ (by decide);exact hx

theorem negativeBit (x : ℕ) :
    bit (Cmp.lt.on 64 true x 0) = bit (decide (Lachesis.toInt 64 x < 0)) := rfl

variable (b : Stage p)
def scaled := b.magnitude*b.factor
def multiple := b.divisor*Signed.magnitude b.guess
def lhs := encoded (decide (b.center < 0)) b.scaled
def rhs := encoded (decide (Lachesis.toInt 64 b.guess < 0)) b.multiple
def remainder := (b.lhs+2^192-b.rhs)%2^192

def persistent (pos i : ℕ) := [(273,p.extras),(272,pos)] ++ b.centerRegs i
def products (pos i : ℕ) :=
  let a := TripleWord.split b.scaled
  let c := TripleWord.split b.multiple
  point 414 ([(340,a.1.1),(341,a.1.2),(345,a.2),(364,c.1.1),(356,c.1.2),(360,c.2),
    (338,0),(315,b.sign),(350,bit (decide (Lachesis.toInt 64 b.guess < 0))),
    (349,b.guess)] ++ b.persistent pos i)
def operands (pos i : ℕ) :=
  let a := TripleWord.split b.lhs
  let c := TripleWord.split b.rhs
  point 452 ([(378,a.1.1),(377,a.1.2),(379,a.2),(394,c.1.1),(393,c.1.2),(392,c.2),
    (349,b.guess)] ++ b.persistent pos i)

def checkpoint (pc top q r pos i : ℕ) :=
  let w := TripleWord.split r
  point pc ([(395,w.1.1),(399,w.1.2),(top,w.2),(349,q)] ++ b.persistent pos i)

def initial (pos i : ℕ) := b.checkpoint 475 413 b.guess b.remainder pos i

variable {b}

theorem Valid.scaled_lt (h : b.Valid) : b.scaled < 2^192 :=
  product_lt b.magnitude_lt h.factor_lt

theorem Valid.multiple_lt (h : b.Valid) : b.multiple < 2^192 :=
  product_lt h.divisor_range.2 (Signed.magnitude_lt b.guess_lt)

theorem Valid.times (h : b.Valid) (hc : Screen.At .gadget (p.prog heap) u) (pos i : ℕ) :
    Through (p.prog heap) u blank blank M (b.estimated pos i) M (b.products pos i) := by
  have num := TripleWord.times_eq b.magnitude_lt h.factor_lt
  have den := TripleWord.times_eq h.divisor_range.2 (Signed.magnitude_lt b.guess_lt)
  have op : TripleWord.times (limbs b.divisor) ((AluOp.max 64 true).apply
      [b.guess,(AluOp.neg 64).apply [b.guess]]) = TripleWord.split b.multiple := by
    rw [Candidate.abs_eq b.guess_lt];exact den
  have l := congrArg (fun x : Triple => x.1.1) num
  have m := congrArg (fun x : Triple => x.1.2) num
  have t := congrArg Prod.snd num
  have a := congrArg (fun x : Triple => x.1.1) op
  have c := congrArg (fun x : Triple => x.1.2) op
  have z := congrArg Prod.snd op
  refine through (path:=.block 35 [] .stop) hc ?_
  exact path%[35,rfl,rfl,congrArg some l,congrArg some m,congrArg some t,
    congrArg some a,congrArg some c,congrArg some z,rfl,rfl,
    congrArg some (negativeBit b.guess),kept% 48]

theorem Valid.signedProducts (h : b.Valid) (hc : Screen.At .gadget (p.prog heap) u) (pos i : ℕ) :
    Through (p.prog heap) u blank blank M (b.products pos i) M (b.operands pos i) := by
  have num := TripleWord.signed_eq h.scaled_lt (decide (b.center < 0))
  have op := TripleWord.signed_eq h.multiple_lt (decide (Lachesis.toInt 64 b.guess < 0))
  have l := congrArg (fun x : Triple => x.1.1) num
  have m := congrArg (fun x : Triple => x.1.2) num
  have t := congrArg Prod.snd num
  have a := congrArg (fun x : Triple => x.1.1) op
  have c := congrArg (fun x : Triple => x.1.2) op
  have z := congrArg Prod.snd op
  refine through (path:=.block 38 [] .stop) hc ?_
  exact path%[38,rfl,rfl,congrArg some l,congrArg some m,congrArg some t,
    congrArg some a,congrArg some c,congrArg some z,kept% 48]

theorem Valid.subtract (h : b.Valid) (hc : Screen.At .gadget (p.prog heap) u) (pos i : ℕ) :
    Through (p.prog heap) u blank blank M (b.operands pos i) M (b.initial pos i) := by
  have lt : b.rhs < 2^192 := encoded_lt h.multiple_lt _
  have d := TripleWord.subtract_eq b.lhs lt
  have l := congrArg (fun x : Triple => x.1.1) d
  have m := congrArg (fun x : Triple => x.1.2) d
  have t := congrArg Prod.snd d
  refine through (path:=.block 23 [] .stop) hc ?_
  exact path%[23,rfl,rfl,congrArg some l,congrArg some m,congrArg some t,kept% 48]

theorem Valid.remainder (h : b.Valid) (hc : Screen.At .gadget (p.prog heap) u) (pos i : ℕ) :
    Through (p.prog heap) u blank blank M (b.estimated pos i) M (b.initial pos i) :=
  ((h.times hc pos i).chain (h.signedProducts hc pos i)).chain (h.subtract hc pos i)
end Stage


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
