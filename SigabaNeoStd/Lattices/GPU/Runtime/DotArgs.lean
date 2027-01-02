import SigabaNeoStd.Lattices.GPU.Runtime.Mod64
import SigabaNeoStd.Lattices.GPU.Runtime.Wide
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeDot

namespace SigabaNeo.Lattices.GPU.Runtime.Dot
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5200000

open Regs Reduction DoubleWord
local notation "B" => (2^64 : ℕ)
abbrev code := dot_kernel.body

/-! One inner product per row and CRT slot. The right operand can consist
of complete polynomials, or a single scalar per column. -/
open BitOps

structure Input where
  s : Shape
  scalar : Bool
  x : ℕ → ℕ
  y : ℕ → ℕ

namespace Input
def args (v : Input) := [v.scalar.toNat]
def size (v : Input) := v.s.rows*v.s.stride
def rhs (v : Input) : Buffer :=
  if v.scalar then ⟨8,v.s.cols,v.y⟩ else ⟨v.s.width,v.s.cols*v.s.stride,v.y⟩
def slot (v : Input) (i : ℕ) := i%v.s.stride
def row (v : Input) (i : ℕ) := i/v.s.stride*v.s.cols
def left (v : Input) (i k : ℕ) := (v.row i+k)*v.s.stride+v.slot i
def right (v : Input) (i k : ℕ) := k*v.s.stride+v.slot i
def a (v : Input) (i k : ℕ) := v.s.atWord v.x (v.left i k)
def b (v : Input) (i k : ℕ) := v.rhs.get (if v.scalar then k else v.right i k)
def q (v : Input) (i : ℕ) := v.s.q (v.slot i)
def acc (v : Input) (i n : ℕ) :=
  (∑ k ∈ Finset.range n, v.a i k*v.b i k) % v.q i
def value (v : Input) (i : ℕ) := v.acc i v.s.cols
def call (v : Input) : Invocation 2 :=
  ⟨v.size,v.s.params v.args,![v.s.matrix v.x,v.rhs],v.s.width,v.size,.empty,0⟩

def regs (v : Input) (L : PtxHeapLayout 2 1) (i : ℕ) : Bindings :=
  [(18,i),(20,v.size),(29,v.call.step),(11,v.s.stride),(7,L.paramsAddr),(8,v.s.cols),
   (9,v.s.limbs),(10,v.s.degree),(22,inverse v.s.degree),(23,inverse v.s.limbs),
   (24,inverse v.s.stride),(25,v.s.width),(26,L.outViewsDescAddr),
   (32,tailAddr L.paramsAddr v.s.limbs),(33,L.inViewsDescAddr)]

def cycle (v : Input) (L : PtxHeapLayout 2 1) : Cycle :=
  ⟨31,394,393,319,v.regs L⟩

end Input

variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 2 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i : ℕ}

structure Valid (v : Input) : Prop where
  shape : v.s.Valid

variable {k : ℕ}
namespace Valid
theorem pos (h : Valid v) : 0 < v.size := Nat.mul_pos h.shape.rows h.shape.stride

theorem limit (h : Valid v) : v.size < 2^62 :=
  (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h.shape.cols)).trans_lt h.shape.bound

theorem q (h : Valid v) (i : ℕ) : 0 < v.q i ∧ v.q i ≤ B := h.shape.q (v.slot i)

theorem slot (h : Valid v) (i : ℕ) : v.slot i < v.s.stride := Nat.mod_lt _ h.shape.stride

theorem cell (h : Valid v) (hi : i < v.size) (hk : k < v.s.cols) : v.row i+k < v.s.polys :=
  Coord.pack (Coord.unpack hi h.shape.stride) hk

theorem left (h : Valid v) (hi : i < v.size) (hk : k < v.s.cols) : v.left i k < v.s.count :=
  Coord.pack (h.cell hi hk) (h.slot _)

theorem right (h : Valid v) (i : ℕ) (hk : k < v.s.cols) :
    v.right i k < v.s.cols*v.s.stride := Coord.pack hk (h.slot _)

theorem rb (h : Valid v) : v.s.cols*v.s.stride < B :=
  (Nat.mul_le_mul_right v.s.stride (Nat.le_mul_of_pos_left _ h.shape.rows)).trans_lt
    (h.shape.bound.trans (by decide : 2^62 < B))

theorem b (h : Valid v) (i k : ℕ) : v.b i k < B := by
  have lim : 2^(8*v.rhs.width) ≤ B := by
    rw [Input.rhs];split
    · exact le_rfl
    · exact h.shape.limit
  exact (v.rhs.fits _).trans_le lim

end Valid

theorem size_eq (h : Valid v) :
    low (low v.s.degree v.s.limbs) v.s.rows = v.call.work := by
  rw [Regs.stride h.shape,low_eq,Nat.mul_comm]
  exact Nat.mod_eq_of_lt (h.limit.trans (by decide : 2^62 < B))

theorem valid (v : Input) (L : PtxHeapLayout 2 1) :
    (v.cycle L).Valid v.call code := by
  rw [Input.cycle]
  exact ⟨rfl,rfl,.inl rfl,fun _ => kept% 15⟩

theorem boot (h : Valid v) (d : Device v.call P L code) (r : Accesses P.init P.init R) :
    Through P t R W P.init (v.call.start t) P.init ((v.cycle L).head v.call (v.call.index t)) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have p0 := r.get (d.io t).params
  have p1 := r.get (d.io t).inputs
  have p2 := r.get (d.io t).outputs
  have cols := u.header (j:=1) args rfl h.shape.small.2.1
  have limbs := u.header (j:=3) args rfl h.shape.small.2.2.2.1
  have degree := u.header (j:=2) args rfl h.shape.small.2.2.1
  have rows := u.header (j:=0) args rfl h.shape.small.1
  have idg := u.header (j:=6) args rfl (inverse_lt v.s.degree)
  have il := u.header (j:=7) args rfl (inverse_lt v.s.limbs)
  have isx := u.header (j:=8) args rfl (inverse_lt v.s.stride)
  have word := u.header (j:=4) args rfl h.shape.width_lt
  have len := congrArg some (Regs.stride h.shape)
  have cmp := Regs.guard t (size_eq h) h.limit
  have ix := congrArg some (Regs.index t)
  have count := congrArg some (size_eq h)
  have stride := congrArg some (Regs.step v.call)
  let reads : List Scalar.Access :=
    [.load L.paramsAddr,.load L.inViewsDescAddr,.load L.outViewsDescAddr,.load v.s.cols,
     .load v.s.limbs,.load v.s.degree,.load v.s.rows]
  rw [Cycle.head]
  split
  · rename_i active
    have enter := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr active)))
    rw [Input.cycle]
    refine through (path:=.block 18 reads (.branch false
      (.block 12 [.load (inverse v.s.degree),.load (inverse v.s.limbs),.load (inverse v.s.stride),.load v.s.width]
      .stop))) (d.code t) ?_
    exact path%[p0,p1,p2,1,cols,limbs,degree,8,rows,2,enter,idg,il,isx,word,8,rfl,rfl,ix,count,
      stride,len,kept% 11]
  · rename_i idle
    have leave := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    rw [show (v.cycle L).last = 394 by unfold Input.cycle;rfl]
    refine through (path:=.block 18 reads (.branch true .stop)) (d.code t) ?_
    exact path%[p0,p1,p2,1,cols,limbs,degree,8,rows,2,leave,rfl,rfl,True.intro]

def accumStep (v : Input) (i k a : ℕ) :=
  sumWord (Wide.product (v.b i k) a (v.q i)) (v.acc i k) (v.q i%B)

theorem step_eq (h : Valid v) (i k : ℕ) :
    accumStep v i k (v.a i k) = v.acc i (k+1) := by
  have q := h.q i
  have a : v.a i k < B := h.shape.at_lt _ _
  have z : v.acc i k < v.q i := Nat.mod_lt _ q.1
  rw [accumStep,Wide.product_eq (h.b i k) a q.1 q.2,sum_eq (Nat.mod_lt _ q.1) z q.2,
    Input.acc,Input.acc,Finset.sum_range_succ,Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_comm,
    Nat.mul_comm (v.b i k)]

theorem narrow_step (h : Valid v) (w : v.s.width = 4) (i k : ℕ) :
    accumStep v i k (IntOp.extend (v.a i k)) = v.acc i (k+1) := by
  have lt : v.a i k < 2^(8*v.s.width) := (v.s.matrix v.x).fits _
  rw [w] at lt
  rw [IntOp.extend_eq lt,step_eq h]

def xIndex (v : Input) (i k : ℕ) :=
  plus (low (plus (v.row i) k) v.s.stride) (v.slot i)
def yIndex (v : Input) (i k : ℕ) := plus (low k v.s.stride) (v.slot i)

theorem xIndex_eq (h : Valid v) (hi : i < v.size) (hk : k < v.s.cols) :
    xIndex v i k = v.left i k := by
  simp only [xIndex,plus_eq,low_eq,Nat.mod_add_mod,Nat.mod_mul_mod]
  exact Nat.mod_eq_of_lt ((h.left hi hk).trans (h.shape.bound.trans (by decide : 2^62 < B)))

theorem yIndex_eq (h : Valid v) (i : ℕ) (hk : k < v.s.cols) :
    yIndex v i k = v.right i k := by
  rw [yIndex,Coord.low_add]
  exact Nat.mod_eq_of_lt ((h.right i hk).trans h.rb)

def ptrX (v : Input) (L : PtxHeapLayout 2 1) (i k : ℕ) :=
  plus (L.inAddrs 0) (scaled (v.left i k) 3)

def ptrY (L : PtxHeapLayout 2 1) (k : ℕ) := plus (L.inAddrs 1) (scaled k 3)

theorem ptrX_succ (v : Input) (L : PtxHeapLayout 2 1) (i k : ℕ) :
    plus (ptrX v L i k) (scaled v.s.stride 3) = ptrX v L i (k+1) := by
  simp only [ptrX,Input.left,plus_eq,scaled_eq (by decide : 3 ≤ 64),base,Nat.add_mod_mod,
    Nat.mod_add_mod]
  congr 1;ring

theorem ptrY_succ (L : PtxHeapLayout 2 1) (k : ℕ) :
    plus (ptrY L k) 8 = ptrY L (k+1) := by
  simp only [ptrY,plus_eq,scaled_eq (by decide : 3 ≤ 64),base,Nat.add_mod_mod,Nat.mod_add_mod]
  congr 1;ring

end SigabaNeo.Lattices.GPU.Runtime.Dot
