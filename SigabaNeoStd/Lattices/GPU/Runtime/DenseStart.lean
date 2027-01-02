import SigabaNeoStd.Lattices.GPU.Runtime.DenseArgs

namespace SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Dense
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5200000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {f : Dense} {P : Machine (v.call (.dense f)).Id}
  {L : PtxHeapLayout 2 1} {R W : Loc → Prop} {M : Mem}
  {t : (v.call (.dense f)).Id} {i k j b x : ℕ}

theorem valid (v : Input) (f : Dense) (L : PtxHeapLayout 2 1) :
    (f.cycle v L).Valid (v.call (.dense f)) code := ⟨rfl,rfl,.inl rfl,fun _ => kept% 20⟩

theorem length_eq (f : Dense) (v : Input) :
    IntOp.choose v.s.degree 1 (IntOp.bit f.convolution) = f.length v := by
  rw [IntOp.choose_eq,length]

theorem pred_eq (b : Bool) :
    AluOp.apply (.setp .eq 64 true) [b.toNat,1] = IntOp.bit b := by cases b <;> rfl

theorem boot (h : Valid v (.dense f)) (d : Device (v.call (.dense f)) P L code)
    (r : Accesses P.init P.init R) :
    Through P t R W P.init (v.selected L (.dense f) t) P.init
      ((f.cycle v L).head (v.call (.dense f)) ((v.call (.dense f)).index t)) := by
  have u := source (d.io t) r
  have args : (v.call (.dense f)).params = v.s.params (v.args (.dense f)) := rfl
  have compact := u.viaTail (j:=2) args rfl (bool_lt f.compact)
  rw [← tail_eq v L] at compact
  have cmp := Regs.guard (p:=v.call (.dense f)) t h.size h.limit
  have ix := congrArg some (Regs.index t)
  have ct := congrArg some h.size
  have step := congrArg some (Regs.step (v.call (.dense f)))
  have eq := pred_eq f.convolution
  have len := (congrArg (IntOp.choose v.s.degree 1) eq).trans (length_eq f v)
  rw [Cycle.head]
  split
  · rename_i active
    have take := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr active)))
    refine through (path:=.block 11 [.load f.compact.toNat] (.branch false (.block 5 []
      .stop))) (d.code t) ?_
    exact path%[compact,10,take,5,rfl,rfl,ix,ct,step,congrArg some len,congrArg some eq,kept% 15]
  · rename_i idle
    have take := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    refine through (path:=.block 11 [.load f.compact.toNat] (.branch true .stop)) (d.code t) ?_
    exact path%[compact,10,take,rfl,rfl,True.intro]

def outerRegs (f : Dense) (v : Input) (L : PtxHeapLayout 2 1) (i k : ℕ) :=
  [(584,k),(549,v.s.j i),(561,v.s.q i%B),(566,(Wide.mu (v.s.q i)).1),
   (567,(Wide.mu (v.s.q i)).2),(581,low (v.row i) v.terms),(585,v.col i),
   (589,v.start i)] ++ f.regs v L i
def outer (f : Dense) (v : Input) (L : PtxHeapLayout 2 1) (i k : ℕ) :=
  if k < v.terms then point 706 ((548,f.acc v i k)::f.outerRegs v L i k)
  else point 999 ((548,f.acc v i k)::f.regs v L i)

theorem start_eq (h : Valid v (.dense f)) (hi : i < v.s.count) :
    minus (modWord i v.s.stride (inverse v.s.stride))
      (modWord i v.s.degree (inverse v.s.degree)) = v.start i := by
  rw [mod_eq (h.small hi) h.shape.stride h.shape.small.2.2.2.2.1,
    mod_eq (h.small hi) h.shape.degree h.shape.small.2.2.1]
  change minus (v.slot i) (v.s.j i) = v.slot i-v.s.j i
  have a := Valid.j_le v i
  have b := (h.slot i).trans h.shape.small.2.2.2.2.1
  rw [minus_eq _ _ (by omega)];unfold base;omega

theorem enter (h : Valid v (.dense f)) (d : Device (v.call (.dense f)) P L code)
    (hi : i < v.s.count) (r : Accesses P.init M R) :
    Through P t R W M ((f.cycle v L).body i) M (f.outer v L i 0) := by
  have u := source (d.io t) r
  have args : (v.call (.dense f)).params = v.s.params (v.args (.dense f)) := rfl
  have b := h.small hi
  have q := u.modulus args h.shape b
  have pair := u.pair args (h.shape.limb i) (Regs.limb h.shape b)
  have take := congrArg some ((zero64 h.limitTerms).trans (decide_eq_false h.terms.ne'))
  have pb := Coord.top b v.s.stride
  have p := div_eq b h.shape.stride h.shape.small.2.2.2.2.1
  have row := congrArg some (congrArg (fun z => low (divWord z v.s.cols (inverse v.s.cols)) v.terms)
    p |>.trans (congrArg (fun z => low z v.terms) (div_eq pb h.shape.cols h.shape.small.2.1)))
  have col := congrArg some ((congrArg (fun z => modWord z v.s.cols (inverse v.s.cols)) p).trans
    (mod_eq pb h.shape.cols h.shape.small.2.1))
  have j := congrArg some (mod_eq b h.shape.degree h.shape.small.2.2.1)
  have base := congrArg some (start_eq h hi)
  rw [outer,ite_eq_left h.terms]
  refine through (path:=
    .block 26 [.load (v.s.q i%B),.load ((Wide.mu (v.s.q i)).1),.load ((Wide.mu (v.s.q i)).2)]
    (.branch false (.block 22 [] .stop))) (d.code t) ?_
  exact path%[18,q,4,pair.1,pair.2,1,take,22,rfl,rfl,rfl,rfl,j,rfl,rfl,rfl,row,col,base,kept% 20]

end SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Dense
