import SigabaNeoStd.Lattices.GPU.Runtime.Addresses
import SigabaNeoStd.Lattices.GPU.Runtime.Correction
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeMatrixAdd
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeMatrixSub
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeMatrixNeg

namespace SigabaNeo.Lattices.GPU.Runtime.Arithmetic
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

/-! Addition, subtraction and negation on arbitrary, possibly unreduced,
32-bit or 64-bit representatives. All three kernels use the same launch
shape and the same limb and reciprocal lookup. -/

open Reduction Regs
local notation "B" => (2^64 : ℕ)

inductive Op where
  | add | sub | neg

def Op.arity : Op → ℕ
  | .neg => 1
  | _ => 2

def Op.program : Op → PtxProgram
  | .add => matrixAdd_prog
  | .sub => matrixSub_prog
  | .neg => matrixNeg_prog

def Op.image : Op → Artifact
  | .add => matrixAddArt
  | .sub => matrixSubArt
  | .neg => matrixNegArt

abbrev Op.code (o : Op) := o.program.decoded.body

def Op.last : Op → ℕ
  | .add => 139
  | .sub => 135
  | .neg => 113

def Op.wide : Op → ℕ
  | .add => 86
  | .sub => 84
  | .neg => 73

def Op.param : Op → ℕ
  | .neg => 8
  | _ => 7

theorem Op.exit (o : Op) : o.code[o.last]? = some (none,.exit) := by cases o <;> rfl

def argument (s : Shape) (o : Op) (x y : ℕ → ℕ) : Invocation o.arity :=
  ⟨s.count,s.params [],fun k => s.matrix (if k.val = 0 then x else y),
    s.width,s.count,.empty,0⟩

def result (s : Shape) (o : Op) (x y : ℕ → ℕ) (i : ℕ) : ℕ :=
  let a := s.residue x i
  let b := s.residue y i
  let q := s.q i
  match o with
  | .add => (a+b)%q
  | .sub => (a+q-b)%q
  | .neg => (q-a)%q

def reduced (s : Shape) (x : ℕ → ℕ) (i : ℕ) :=
  modWord (s.atWord x i) (s.q i%B) (Barrett.reciprocal (s.q i)/B)

def word (s : Shape) (o : Op) (x y : ℕ → ℕ) (i : ℕ) :=
  let a := reduced s x i
  let b := reduced s y i
  let q := s.q i%B
  match o with
  | .add => sumWord b a q
  | .sub => subWord a b q
  | .neg => negWord a q

variable {a : ℕ} {s : Shape} {o : Op} {x y : ℕ → ℕ} {p : Invocation a}
  {L : PtxHeapLayout a 1} {P : Machine p.Id} {t : p.Id} {M : Mem}
  {R W : Loc → Prop} {i : ℕ}

theorem word_eq (h : s.Valid) (o : Op) (x y : ℕ → ℕ) (i : ℕ) :
    word s o x y i = result s o x y i := by
  have q := h.q i
  have r (z : ℕ → ℕ) : reduced s z i = s.residue z i :=
    reduce_eq (h.at_lt z i) q.1 q.2
  have b (z : ℕ → ℕ) : s.residue z i < s.q i := Nat.mod_lt _ q.1
  cases o <;> simp only [word,result,r]
  · rw [sum_eq (b _) (b _) q.2,Nat.add_comm]
  · exact sub_eq (b _) (b _) q.2
  · exact neg_eq (b _) q.2

def regs (s : Shape) (o : Op) (p : Invocation a) (L : PtxHeapLayout a 1) (i : ℕ) :
    Bindings :=
  [(18,i),(25,s.count),(31,p.step),(o.param,L.paramsAddr),
   (o.param+1,inverse s.degree),(o.param+2,inverse s.limbs),
   (11,L.outAddrs 0),(22,s.limbs),(24,s.degree),(32,L.inViewsDescAddr)]

def loopPC (s : Shape) (o : Op) := if s.width = 4 then 32 else o.wide

def head (s : Shape) (o : Op) (p : Invocation a) (L : PtxHeapLayout a 1) (i : ℕ) :=
  if i < s.count then point (loopPC s o) (regs s o p L i) else point o.last []

theorem boot (h : s.Valid) (args : p.params = s.params []) (d : Device p P L o.code)
    (acc : Accesses P.init P.init R) :
    Through P t R W P.init (p.start t) P.init (head s o p L (p.index t)) := by
  have u := source (d.io t) acc
  have h0 := acc.get (d.io t).params
  have h1 := acc.get (d.io t).inputs
  have h2 := acc.get (d.io t).outputs
  have rows := u.header (j:=0) args rfl h.small.1
  have cols := u.header (j:=1) args rfl h.small.2.1
  have degree := u.header (j:=2) args rfl h.small.2.2.1
  have limbs := u.header (j:=3) args rfl h.small.2.2.2.1
  have width := u.header (j:=4) args rfl h.width_lt
  have nd := u.header (j:=6) args rfl (inverse_lt s.degree)
  have nl := u.header (j:=7) args rfl (inverse_lt s.limbs)
  have outs := u.output
  have compare : IntOp.taken (IntOp.geU 64
      (DoubleWord.plus (IntOp.wide t.1 256) (IntOp.extend t.2))
      (DoubleWord.low (DoubleWord.low (DoubleWord.low s.cols s.rows) s.limbs) s.degree)) =
      decide (s.count ≤ p.index t) := by
    rw [Regs.index,Regs.count h,IntOp.geU_eq
      ((p.index_lt t).trans (p.step_lt.trans (by decide : 2^39 < B)))
      (h.bound.trans (by decide : 2^62 < B)),IntOp.taken_bit]
  have widthTest : IntOp.taken (AluOp.apply (.setp .eq 64 true) [s.width,4]) =
      decide (s.width = 4) := by rw [eq64 h.width_lt (by decide),IntOp.taken_bit]
  unfold head
  split
  · rename_i hi
    have entered := congrArg some (compare.trans (decide_eq_false (Nat.not_le.mpr hi)))
    have k := congrArg some (Regs.index t)
    have n := congrArg some (Regs.count h)
    have jump := congrArg some (Regs.step p)
    unfold loopPC
    split
    · rename_i w
      have flag := congrArg some (widthTest.trans (decide_eq_true w))
      cases o <;> refine through (path := .block 23
        [.load L.paramsAddr,.load L.inViewsDescAddr,.load L.outViewsDescAddr,
         .load (inverse s.degree),.load (inverse s.limbs),.load (L.outAddrs 0),
         .load s.cols,.load s.rows,.load s.limbs,.load s.degree]
        (.branch false (.block 6 [.load s.width] (.branch true .stop)))) (d.code t) ?_
      all_goals
        first
        | exact path%[h0,h1,h2,1,nd,nl,1,outs,7,cols,rows,1,limbs,1,degree,2,entered,
            width,5,flag,rfl,rfl,k,n,jump,kept% 7]
        | exact path%[h0,h1,h2,2,nd,nl,outs,7,cols,rows,1,limbs,1,degree,2,entered,
            width,5,flag,rfl,rfl,k,n,jump,kept% 7]
    · rename_i w
      have flag := congrArg some (widthTest.trans (decide_eq_false w))
      cases o <;> refine through (path := .block 23
        [.load L.paramsAddr,.load L.inViewsDescAddr,.load L.outViewsDescAddr,
         .load (inverse s.degree),.load (inverse s.limbs),.load (L.outAddrs 0),
         .load s.cols,.load s.rows,.load s.limbs,.load s.degree]
        (.branch false (.block 6 [.load s.width] (.branch false (.branch true .stop)))))
        (d.code t) ?_
      all_goals
        first
        | exact path%[h0,h1,h2,1,nd,nl,1,outs,7,cols,rows,1,limbs,1,degree,2,entered,
            width,5,flag,rfl,rfl,rfl,k,n,jump,kept% 7]
        | exact path%[h0,h1,h2,2,nd,nl,outs,7,cols,rows,1,limbs,1,degree,2,entered,
            width,5,flag,rfl,rfl,rfl,k,n,jump,kept% 7]
  · rename_i hi
    have done := congrArg some (compare.trans (decide_eq_true (Nat.le_of_not_gt hi)))
    cases o <;> refine through (path := .block 23
      [.load L.paramsAddr,.load L.inViewsDescAddr,.load L.outViewsDescAddr,
       .load (inverse s.degree),.load (inverse s.limbs),.load (L.outAddrs 0),
       .load s.cols,.load s.rows,.load s.limbs,.load s.degree]
      (.branch true .stop)) (d.code t) ?_
    all_goals
      first
      | exact path%[h0,h1,h2,1,nd,nl,1,outs,7,cols,rows,1,limbs,1,degree,2,done,rfl,rfl,True.intro]
      | exact path%[h0,h1,h2,2,nd,nl,outs,7,cols,rows,1,limbs,1,degree,2,done,rfl,rfl,True.intro]

end SigabaNeo.Lattices.GPU.Runtime.Arithmetic
