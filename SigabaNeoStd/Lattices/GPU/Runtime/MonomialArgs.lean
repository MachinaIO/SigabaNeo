import SigabaNeoStd.Lattices.GPU.Runtime.Negacyclic
import SigabaNeoStd.Lattices.GPU.Runtime.Power
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeMultiplyMonomial

namespace SigabaNeo.Lattices.GPU.Runtime.Monomial
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5800000

open Regs Reduction DoubleWord
local notation "B" => (2^64 : ℕ)
abbrev code := multiplyMonomial_kernel.body

/-! Multiplication by a monomial in the coefficient or evaluation basis.
The exponent is read once per lane and may be an arbitrary-length integer. -/
open BitOps

structure Input where
  s : Shape
  eval : Bool
  words : ℕ
  exponent : ℕ → ℕ
  roots : ℕ → ℕ
  x : ℕ → ℕ

namespace Input
def args (v : Input) :=
  let pair := Wide.mu v.s.period
  [v.eval.toNat,v.words,pair.1,pair.2] ++
    if v.eval then List.ofFn fun j : Fin v.s.limbs => v.roots j else []
def data (v : Input) : Buffer := ⟨8,v.words+1,v.exponent⟩
def k (v : Input) :=
  if v.words = 0 then signed (v.data.get 0) v.s.period
  else Multiword.residue v.data 0 v.words v.s.period
def src (v : Input) (i : ℕ) := (v.s.period-v.k+v.s.j i)%v.s.period
def position (v : Input) (i : ℕ) := v.s.position i (v.src i%v.s.degree)
def coeff (v : Input) (i : ℕ) :=
  let a := v.s.atWord v.x (v.position i)%v.s.q i
  if v.src i < v.s.degree then a else (v.s.q i-a)%v.s.q i
def e (v : Input) (i : ℕ) := v.s.exponent i*v.k%v.s.period
def root (v : Input) (i : ℕ) := v.roots (v.s.limb i)%B
def value (v : Input) (i : ℕ) :=
  if v.eval then ((v.root i ^ v.e i)%v.s.q i)*v.s.atWord v.x i%v.s.q i else v.coeff i
def call (v : Input) : Invocation 2 :=
  ⟨v.s.count,v.s.params v.args,![v.data,v.s.matrix v.x],v.s.width,v.s.count,.empty,0⟩

def common (v : Input) (L : PtxHeapLayout 2 1) : Bindings :=
  [(7,L.paramsAddr),(8,v.s.rows),(9,v.s.cols),(10,inverse v.s.degree),(11,inverse v.s.limbs),
   (12,v.s.width),(13,v.s.limbs),(15,v.s.degree),(16,v.s.period),
   (18,plus L.paramsAddr (scaled (low v.s.limbs 3) 3)),
   (19,(Wide.mu v.s.period).1),(20,(Wide.mu v.s.period).2),(23,L.inViewsDescAddr)]

def initial (v : Input) (L : PtxHeapLayout 2 1) (t : v.call.Id) :=
  [(0,t.1.val),(1,256),(2,t.2.val),(3,v.call.blocks),(6,L.outViewsDescAddr),
   (14,low v.s.limbs 3)] ++ v.common L

def regs (v : Input) (L : PtxHeapLayout 2 1) (i : ℕ) : Bindings :=
  [(114,i),(117,v.s.count),(126,v.call.step),(119,minus v.s.period v.k),
   (120,plus (low v.s.limbs 3) 13),(127,L.outViewsDescAddr),(128,BitReverse.count v.s.degree),
   (25,v.k)] ++ v.common L

def cycle (v : Input) (L : PtxHeapLayout 2 1) : Cycle :=
  ⟨153,566,565,450,v.regs L⟩

end Input

variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 2 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}

structure Valid (v : Input) : Prop where
  shape : v.s.Valid
  words : v.words < B
  radix : v.eval = true → v.s.RadixTwo

theorem Valid.pos (h : Valid v) : 0 < v.s.count := h.shape.count
theorem Valid.limit (h : Valid v) : v.s.count < 2^62 := h.shape.bound
theorem size_eq (h : Valid v) : low (low (low v.s.cols v.s.rows) v.s.limbs) v.s.degree =
    v.call.work := Regs.count h.shape

theorem Valid.k (h : Valid v) : v.k < v.s.period := by
  rw [Input.k];split
  · exact signed_lt h.shape.period.1 _
  · exact Multiword.below _ _ _ h.shape.period.1

theorem Valid.coeff (h : Valid v) (hi : i < v.s.count) : v.position i < v.s.count :=
  h.shape.position hi (Nat.mod_lt _ h.shape.degree)

theorem valid (v : Input) (L : PtxHeapLayout 2 1) :
    (v.cycle L).Valid v.call code := ⟨rfl,rfl,.inl rfl,fun _ => kept% 21⟩

def head (v : Input) (L : PtxHeapLayout 2 1) (t : v.call.Id) (b x : ℕ) :=
  let rs := [(25,x),(24,L.inAddrs 0)] ++ v.initial L t
  if b = 0 then point 102 rs else point 24 ([(21,b),(26,scaled b 3)] ++ rs)

def selected (v : Input) (L : PtxHeapLayout 2 1) (t : v.call.Id) :=
  if v.words = 0 then point 109 (v.initial L t) else head v L t v.words 0

def ready (v : Input) (L : PtxHeapLayout 2 1) (t : v.call.Id) :=
  point 131 ((25,v.k)::v.initial L t)

theorem beginExponent (h : Valid v) (d : Device v.call P L code) (r : Accesses P.init P.init R) :
    Through P t R W P.init (v.call.start t) P.init (selected v L t) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have p0 := r.get (d.io t).params
  have p1 := r.get (d.io t).inputs
  have p2 := r.get (d.io t).outputs
  have rows := u.header (j:=0) args rfl h.shape.small.1
  have cols := u.header (j:=1) args rfl h.shape.small.2.1
  have degree := u.header (j:=2) args rfl h.shape.small.2.2.1
  have limbs := u.header (j:=3) args rfl h.shape.small.2.2.2.1
  have word := u.header (j:=4) args rfl h.shape.width_lt
  have idg := u.header (j:=6) args rfl (inverse_lt v.s.degree)
  have il := u.header (j:=7) args rfl (inverse_lt v.s.limbs)
  have lo := u.byScale (j:=2) args rfl (lo_lt (Barrett.reciprocal v.s.period))
  have hi := u.byScale (j:=3) args rfl (hi_lt (Reciprocal.reciprocal_lt v.s.period))
  have size := u.byScale (j:=1) args rfl h.words
  have period := congrArg some h.shape.shift
  let reads : List Scalar.Access :=
    [.load L.paramsAddr,.load L.inViewsDescAddr,.load L.outViewsDescAddr,.load v.s.rows,
     .load v.s.cols,.load (inverse v.s.degree),.load (inverse v.s.limbs),.load v.s.width,
     .load v.s.limbs,.load v.s.degree,.load ((Wide.mu v.s.period).1),.load ((Wide.mu v.s.period).2),
     .load v.words]
  by_cases z : v.words = 0
  · have take := congrArg some ((zero64 h.words).trans (decide_eq_true z))
    simp only [selected,ite_eq_left z]
    refine through (path:=
      .block 20 reads
      (.branch true .stop)) (d.code t) ?_
    exact path%[p0,p1,p2,1,rows,cols,idg,il,word,limbs,1,degree,3,lo,hi,size,2,take,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,period,kept% 4]
  · have take := congrArg some ((zero64 h.words).trans (decide_eq_false z))
    simp only [selected,head,ite_eq_right z]
    refine through (path:=
      .block 20 reads
      (.branch false (.block 3 [.load (L.inAddrs 0)] .stop))) (d.code t) ?_
    exact path%[p0,p1,p2,1,rows,cols,idg,il,word,limbs,1,degree,3,lo,hi,size,2,take,u.input 0,2,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,period,
      kept% 4]

theorem start (h : Valid v) (d : Device v.call P L code) :
    Through P t R W P.init (ready v L t) P.init ((v.cycle L).head v.call (v.call.index t)) := by
  have cmp := Regs.guard t (size_eq h) h.limit
  rw [Cycle.head]
  split
  · rename_i active
    have enter := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr active)))
    refine through (path:=.block 11 [] (.branch false (.block 10 [] .stop))) (d.code t) ?_
    exact path%[11,enter,10,rfl,rfl,congrArg some (Regs.index t),congrArg some (size_eq h),
      congrArg some (Regs.step v.call),rfl,rfl,rfl,congrArg some (BitReverse.count_raw v.s.degree),kept% 14]
  · rename_i idle
    have leave := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    refine through (path:=.block 11 [] (.branch true .stop)) (d.code t) ?_
    exact path%[11,leave,rfl,rfl,True.intro]

end SigabaNeo.Lattices.GPU.Runtime.Monomial
