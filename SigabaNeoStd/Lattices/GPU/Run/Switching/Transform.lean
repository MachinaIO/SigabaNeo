import SigabaNeoStd.Lattices.GPU.Run.Switching.Geometry
import SigabaNeoStd.GPU.PTX.Block.Eval

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! The table conversion is a four-phase program. Its specification
uses logical vectors, never registers or shared addresses. Products are
the exact single-correction Shoup operation on two machine words. -/

structure Roots (α : Type*) where
  q : α
  tw : ℕ → α
  sh : ℕ → α

structure ButterflyOps (α : Type*) where
  add : α → α → α → α
  sub : α → α → α → α
  mul : α → α → α → α → α

def ButterflyOps.product (o : ButterflyOps α) (t : Roots α) (i : ℕ) (x : α) :=
  o.mul t.q x (t.tw i) (t.sh i)

def shoup (q a w h : UInt64) := correct q (a*w - hi64 a h*q)

def raw : ButterflyOps UInt64 := ⟨Matrix.add, Matrix.sub, shoup⟩

def butterfly {α : Type*} (o : ButterflyOps α) (tab : Roots α) (inv : Bool)
    (root : ℕ) (x y : α) : α × α :=
  let prod := o.product tab root
  if inv then
    let z := prod y
    (o.add tab.q z x, o.sub tab.q x z)
  else
    (o.add tab.q y x, prod (o.sub tab.q x y))

def pair {α : Type*} (o : ButterflyOps α) (tab : Roots α) (inv : Bool)
    (c : ℕ) (b : Pass) (v : ℕ → α) (j : ℕ) :=
  butterfly o tab inv (b.root c j) (v (b.place j 0)) (v (b.place j 1))

def stage (tab : Roots UInt64) (inv : Bool) (c : ℕ) (b : Pass) (v : Values) (i : ℕ) :=
  let out := pair raw tab inv c b v (b.pair i)
  if b.side i = 0 then out.1 else out.2

theorem stage_at (tab : Roots UInt64) (inv : Bool) (c : ℕ) (b : Pass) (v : Values) (j : ℕ)
    {k : ℕ} (hk : k < 2) :
    stage tab inv c b v (b.place j k) =
      if k = 0 then (pair raw tab inv c b v j).1 else (pair raw tab inv c b v j).2 := by
  simp only [stage,b.pair_place j hk,b.side_place j hk]

def stages (tab : Roots UInt64) (inv : Bool) (c : ℕ) : List Pass → Values → Values
  | [], v => v
  | b :: bs, v => stages tab inv c bs (stage tab inv c b v)

def Tile.levels : Tile → List Pass
  | .line => [.s1,.s2,.s3,.s4,.s5,.s6,.s7]
  | .column => [.s8,.s9,.s10,.s11,.s12,.s13]

def Tile.order (a : Tile) (inv : Bool) := if inv then a.levels else a.levels.reverse

def center (q x : UInt64) :=
  x - (if (shrw 64 q 1).toNat < x.toNat then q else 0)

def negative (x : UInt64) := 2^63 ≤ x.toNat

instance (x : UInt64) : Decidable (negative x) := by unfold negative;infer_instance

def magnitude (x : UInt64) := if negative x then 0-x else x

def lift (q x : UInt64) :=
  let r := magnitude x % q
  if negative x ∧ r ≠ 0 then q-r else r

variable {m : Mode}

def Mode.inverse : Mode → ℕ → ℕ → ℕ
  | .up _, _, row => row
  | .down _, l, _ => l

def Mode.initial : Mode → ℕ → ℕ → ℕ
  | .up _, _, row => row
  | .down _, l, row => row*(l+1)+l

def Mode.diagonal : Mode → ℕ → ℕ → Prop
  | .up _, row, limb => row = limb
  | .down _, _, _ => False

instance (m : Mode) (i j : ℕ) : Decidable (m.diagonal i j) := by
  cases m <;> unfold Mode.diagonal <;> infer_instance

def twBase (inv : Bool) : ℕ := if inv then 8208 else 16

namespace Param

variable (p : Param m)

def tab (inv : Bool) (j : ℕ) : Roots UInt64 :=
  ⟨p.q j,fun i => p.limb j (twBase inv+i),fun i => p.limb j (twBase inv+4096+i)⟩

def multiply (j k i : ℕ) (x : UInt64) :=
  shoup (p.q j) x (p.limb j k) (p.limb j i)

end Param

namespace Dimensions
variable (p : Dimensions m)

def row (c : ℕ) := c/4/p.cols
def col (c : ℕ) := c/4%p.cols
def invLimb (c : ℕ) := m.inverse p.l (c/4)
def srcRow (c : ℕ) := m.initial p.l (c/4)
def readBlock (c : ℕ) := 4*p.row c + c%4
def skip (c : ℕ) := m.diagonal (p.row c) (p.col c)

instance (c : ℕ) : Decidable (p.skip c) := by unfold skip;infer_instance

end Dimensions

namespace Param
variable (p : Param m)

def prepare (x : Data) (c i : ℕ) :=
  let y := x.src (8192*p.srcRow c + Tile.line.pos c i)
  match m with
  | .up _ => p.multiply (p.invLimb c) 2 3 y
  | .down _ => y

def untwist (c i : ℕ) (v : UInt64) :=
  let j := p.invLimb c
  let k := Tile.column.pos c i
  let x := p.multiply j (32784+k) (40976+k) v
  center (p.q j) (match m with
    | .up _ => x
    | .down _ => p.multiply j 4 5 x)

def twist (c i : ℕ) (v : UInt64) :=
  let k := Tile.column.pos c i
  p.multiply (p.col c) (16400+k) (24592+k) (lift (p.q (p.col c)) v)

def finish (x : Data) (c i : ℕ) (v : UInt64) :=
  let j := p.col c
  let k := Tile.line.pos c i
  let r := p.row c
  match m with
  | .up _ => if r = j then p.multiply j 2 3 (x.src (8192*r+k)) else v
  | .down add =>
    let a := x.src (8192*(r*(p.l+1)+j)+k)
    let num := Matrix.add (p.q j) a (p.multiply j 8 9 v)
    let y := p.multiply j 6 7 num
    if add then Matrix.add (p.q j) y (x.quad (8192*((r+1)*p.l+j)+k)) else y

def localInv (x : Data) (c : ℕ) :=
  stages (p.tab true (p.invLimb c)) true c (.line : Tile).levels (p.prepare x c)

def localView (x : Data) : Values :=
  fun k => p.localInv x (Tile.line.owner k) (Tile.line.index k)

def outerInv (x : Data) (c : ℕ) :=
  let v := fun i => p.localView x (Tile.column.word c i)
  stages (p.tab true (p.invLimb c)) true c (.column : Tile).levels v

def coeff (x : Data) (c i : ℕ) := p.untwist c i (p.outerInv x c i)

def coeffView (x : Data) : Values :=
  fun k => p.coeff x (Tile.column.owner k) (Tile.column.index k)

def twisted (x : Data) (c i : ℕ) :=
  p.twist c i (p.coeffView x (Tile.column.word (p.readBlock c) i))

def outerFwd (x : Data) (c : ℕ) :=
  stages (p.tab false (p.col c)) false c Tile.column.levels.reverse (p.twisted x c)

def outerView (x : Data) : Values :=
  fun k => p.outerFwd x (Tile.column.owner k) (Tile.column.index k)

def localFwd (x : Data) (c : ℕ) :=
  let v := fun i => p.outerView x (Tile.line.word c i)
  stages (p.tab false (p.col c)) false c Tile.line.levels.reverse v

def result (x : Data) (c i : ℕ) := p.finish x c i (p.localFwd x c i)

def output (x : Data) : Values :=
  fun k => p.result x (Tile.line.owner k) (Tile.line.index k)

end Param

end SigabaNeo.Lattices.GPU.Switching
