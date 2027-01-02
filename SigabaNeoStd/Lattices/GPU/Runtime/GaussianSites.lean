import SigabaNeoStd.Lattices.GPU.Runtime.GaussianRead

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

/-! All four inlined rejection samplers preserve the same tape cursor.
The other live registers depend on which exponential test called them. -/
inductive Phase where
  | geo (k : ℕ)
  | whole (k q a x : ℕ) (negative : Bool)
  | frac (a x : ℕ) (negative : Bool)

abbrev Site := Option Phase

def tapeRegs (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) (c : Cursor) : Bindings :=
  [(132,cursorAddr v L i c),(134,c.avail),(137,c.buffer)]

def outerRegs (v : Input) (L : PtxHeapLayout 0 1) (i j : ℕ) : Bindings :=
  [(133,j),(141,IntOp.bit (decide (v.center%B=0)))] ++ v.regs L i

def propRegs (x : ℕ) (z : Bool) : Bindings := [(127,x),(128,IntOp.bit z)]
def fracRegs (a x : ℕ) (z : Bool) : Bindings :=
  [(364,(limbs a).1),(368,(limbs a).2)] ++ propRegs x z

def wholeRegs (k q a x : ℕ) (z : Bool) : Bindings :=
  [(138,k),(461,0),(454,q),(455,0)] ++ fracRegs a x z

def carryRegs (s : Site) : Bindings :=
  match s with
  | none => [(138,1)]
  | some (.geo k) => [(135,0),(138,k)]
  | some (.whole k q a x z) => [(135,0),(463,0)] ++ wholeRegs k q a x z
  | some (.frac a x z) => [(135,0)] ++ fracRegs a x z

def savedRegs (v : Input) (L : PtxHeapLayout 0 1) (i j : ℕ) (s : Site) : Bindings :=
  carryRegs s ++ outerRegs v L i j

def argsBelow (s : Site) (n : ℕ) : Bindings :=
  let w := length (n-1)
  match s with
  | none => [(144,cvt w),(146,n)]
  | some (.geo _) => [(181,2^w-1),(182,w),(170,n)]
  | some (.whole ..) => [(478,2^w-1),(479,w),(467,n)]
  | some (.frac ..) => [(542,2^w-1),(543,w),(531,n)]

def beforeRead (v : Input) (L : PtxHeapLayout 0 1) (i j : ℕ) (s : Site) (n : ℕ) (c : Cursor) :=
  let tail := tapeRegs v L i c ++ argsBelow s n ++ savedRegs v L i j s
  match s with
  | none => point 168 ([(147,c.left v.words),(148,1)] ++ tail)
  | some (.geo _) => point 230 ([(136,c.left v.words),(172,1)] ++ tail)
  | some (.whole ..) => point 687 ([(136,c.left v.words),(469,1)] ++ tail)
  | some (.frac ..) => point 817 ([(136,c.left v.words),(533,1)] ++ tail)

def tested (v : Input) (L : PtxHeapLayout 0 1) (i j : ℕ) (s : Site) (n : ℕ) (r : Draw) :=
  let tail := (136,r.cur.left v.words) :: (tapeRegs v L i r.cur ++ argsBelow s n ++ savedRegs v L i j s)
  match s with
  | none => point 198 ([(127,r.value),(135,r.ok.toNat)] ++ tail)
  | some (.geo _) => point 263 ([(174,r.value),(172,r.ok.toNat)] ++ tail)
  | some (.whole ..) => point 720 ([(471,r.value),(469,r.ok.toNat)] ++ tail)
  | some (.frac ..) => point 850 ([(535,r.value),(533,r.ok.toNat)] ++ tail)

def beginBelow (v : Input) (L : PtxHeapLayout 0 1) (i j : ℕ) (p : Phase) (n : ℕ) (c : Cursor) :=
  let tail := (136,c.left v.words) :: (tapeRegs v L i c ++ savedRegs v L i j (some p))
  match p with
  | .geo _ => point 216 ([(170,n),(166,1),(171,c.left v.words),(172,1)] ++ tail)
  | .whole .. => point 673 ([(467,n),(251,1),(468,c.left v.words),(469,1)] ++ tail)
  | .frac .. => point 803 ([(531,n),(527,1),(532,c.left v.words),(533,1)] ++ tail)

def endBelow (v : Input) (L : PtxHeapLayout 0 1) (i j : ℕ) (s : Site) (n : ℕ) (r : Draw) :=
  let tail := (136,r.cur.left v.words) :: (tapeRegs v L i r.cur ++ savedRegs v L i j s)
  match s with
  | none => point 369 ([(127,r.value),(135,r.ok.toNat)] ++ tail)
  | some (.geo _) => point 294 ([(174,r.value),(172,r.ok.toNat),(170,n)] ++ tail)
  | some (.whole ..) => point 751 ([(471,r.value),(469,r.ok.toNat),(467,n)] ++ tail)
  | some (.frac ..) => point 881 ([(535,r.value),(533,r.ok.toNat),(531,n)] ++ tail)

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
