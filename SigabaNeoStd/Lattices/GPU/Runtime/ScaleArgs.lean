import SigabaNeoStd.Lattices.GPU.Runtime.Transfers
import SigabaNeoStd.Lattices.GPU.Runtime.Multiword
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeMatrixScale

namespace SigabaNeo.Lattices.GPU.Runtime.Scale
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5500000

open Regs Reduction DoubleWord
local notation "B" => (2^64 : ℕ)
abbrev code := matrixScale_kernel.body

/-! Scale by either a table of scalar residues or a signed integer of
runtime length. The scalar input always uses full 64-bit words. -/
open BitOps

structure Input where
  s : Shape
  words : ℕ
  scalar : ℕ → ℕ
  x : ℕ → ℕ

namespace Input
def args (v : Input) := [v.words]
def data (v : Input) : Buffer :=
  ⟨8,if v.words = 0 then v.s.limbs else v.words+1,v.scalar⟩
def factor (v : Input) (i : ℕ) :=
  if v.words = 0 then v.data.get (v.s.limb i)
  else Multiword.residue v.data 0 v.words (v.s.q i)
def value (v : Input) (i : ℕ) := v.s.atWord v.x i*v.factor i%v.s.q i

def call (v : Input) : Invocation 2 :=
  ⟨v.s.count,v.s.params v.args,![v.data,v.s.matrix v.x],v.s.width,v.s.count,.empty,0⟩

def regs (v : Input) (L : PtxHeapLayout 2 1) (i : ℕ) : Bindings :=
  [(19,i),(25,v.s.count),(34,v.call.step),(7,L.paramsAddr),(8,inverse v.s.degree),
   (9,inverse v.s.limbs),(10,v.s.limbs),(12,L.outAddrs 0),(24,v.s.degree),
   (29,tailAddr L.paramsAddr v.s.limbs),(35,L.inViewsDescAddr)]

def cycle (v : Input) (L : PtxHeapLayout 2 1) : Cycle :=
  if v.s.width = 4 then ⟨35,461,247,205,v.regs L⟩ else ⟨249,461,460,374,v.regs L⟩

end Input

variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 2 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i : ℕ}

structure Valid (v : Input) : Prop where
  shape : v.s.Valid
  words : v.words < B

theorem Valid.pos (h : Valid v) : 0 < v.s.count := h.shape.count
theorem Valid.limit (h : Valid v) : v.s.count < 2^62 := h.shape.bound
theorem size_eq (h : Valid v) : low (low (low v.s.cols v.s.rows) v.s.limbs) v.s.degree =
    v.call.work := Regs.count h.shape

theorem valid (v : Input) (L : PtxHeapLayout 2 1) :
    (v.cycle L).Valid v.call code := by
  rw [Input.cycle]
  split
  · exact ⟨rfl,rfl,.inr rfl,fun _ => kept% 11⟩
  · exact ⟨rfl,rfl,.inl rfl,fun _ => kept% 11⟩

theorem boot (h : Valid v) (d : Device v.call P L code) (r : Accesses P.init P.init R) :
    Through P t R W P.init (v.call.start t) P.init ((v.cycle L).head v.call (v.call.index t)) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have p0 := r.get (d.io t).params
  have p1 := r.get (d.io t).inputs
  have p2 := r.get (d.io t).outputs
  have idg := u.header (j:=6) args rfl (inverse_lt v.s.degree)
  have il := u.header (j:=7) args rfl (inverse_lt v.s.limbs)
  have limbs := u.header (j:=3) args rfl h.shape.small.2.2.2.1
  have cols := u.header (j:=1) args rfl h.shape.small.2.1
  have rows := u.header (j:=0) args rfl h.shape.small.1
  have degree := u.header (j:=2) args rfl h.shape.small.2.2.1
  have word := u.header (j:=4) args rfl h.shape.width_lt
  have cmp := Regs.guard t (size_eq h) h.limit
  have w := isFour h.shape.width_lt
  have ix := congrArg some (Regs.index t)
  have count := congrArg some (size_eq h)
  have stride := congrArg some (Regs.step v.call)
  let reads : List Scalar.Access :=
    [.load L.paramsAddr,.load L.inViewsDescAddr,.load L.outViewsDescAddr,
     .load (inverse v.s.degree),.load (inverse v.s.limbs),.load v.s.limbs,.load (L.outAddrs 0),
     .load v.s.cols,.load v.s.rows,.load v.s.degree]
  rw [Cycle.head]
  split
  · rename_i active
    have enter := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr active)))
    rw [Input.cycle]
    split
    · rename_i hw
      refine through (path:=.block 23 reads (.branch false (.block 9 [.load v.s.width]
        (.branch true .stop)))) (d.code t) ?_
      exact path%[p0,p1,p2,1,idg,il,limbs,1,u.output,7,cols,rows,2,degree,2,enter,3,word,5,
        congrArg some (w.trans (decide_eq_true hw)),rfl,rfl,ix,count,stride,kept% 8]
    · rename_i hw
      refine through (path:=.block 23 reads (.branch false (.block 9 [.load v.s.width]
        (.branch false (.branch true .stop))))) (d.code t) ?_
      exact path%[p0,p1,p2,1,idg,il,limbs,1,u.output,7,cols,rows,2,degree,2,enter,3,word,5,
        congrArg some (w.trans (decide_eq_false hw)),rfl,rfl,rfl,ix,count,stride,kept% 8]
  · rename_i idle
    have leave := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    rw [show (v.cycle L).last = 461 by unfold Input.cycle;split <;> rfl]
    refine through (path:=.block 23 reads (.branch true .stop)) (d.code t) ?_
    exact path%[p0,p1,p2,1,idg,il,limbs,1,u.output,7,cols,rows,2,degree,2,leave,rfl,rfl,True.intro]

def ready (v : Input) (L : PtxHeapLayout 2 1) (i : ℕ) :=
  let q := v.s.q i
  if v.s.width = 4 then point 151 ([(60,v.factor i),(50,q%B),(55,(Wide.mu q).1),
    (56,(Wide.mu q).2)] ++ v.regs L i)
  else point 364 ([(230,v.factor i),(220,q%B),(225,(Wide.mu q).1),
    (226,(Wide.mu q).2)] ++ v.regs L i)

def head (v : Input) (L : PtxHeapLayout 2 1) (i b x : ℕ) :=
  let q := v.s.q i
  if v.s.width = 4 then
    let rs := [(60,x),(59,L.inAddrs 0),(50,q%B),(55,(Wide.mu q).1),(56,(Wide.mu q).2)] ++ v.regs L i
    if b = 0 then point 140 rs else point 62 ([(57,b),(61,scaled b 3)] ++ rs)
  else
    let rs := [(230,x),(229,L.inAddrs 0),(220,q%B),(225,(Wide.mu q).1),(226,(Wide.mu q).2)] ++ v.regs L i
    if b = 0 then point 353 rs else point 275 ((227,b)::rs)

def selected (v : Input) (L : PtxHeapLayout 2 1) (i : ℕ) :=
  if v.words = 0 then ready v L i else head v L i v.words 0

theorem scalar (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) :
    Through P t R W M ((v.cycle L).body i) M (selected v L i) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have b := hi.trans (h.limit.trans (by decide : 2^62 < B))
  have q := u.modulus args h.shape b
  have pair := u.pair args (h.shape.limb i) (Regs.limb h.shape b)
  have n := u.viaTail (j:=0) args rfl h.words
  have table (eq : v.words = 0) :
      Load (P.env t) R M (.sp .global) 8
        (offset (plus (L.inAddrs 0) (scaled (limbRaw v.s i) 3)) 0) (v.factor i) := by
    have bound : v.s.limb i < v.data.count := by simpa [Input.data,eq] using h.shape.limb i
    rw [Input.factor,ite_eq_left eq,shifted,show limbRaw v.s i = _ from Regs.limb h.shape b]
    exact u.readAt (v:=v.data) 0 rfl bound (j:=3) rfl (by decide)
  rcases h.shape.width with w|w
  · by_cases e : v.words = 0
    · have take := congrArg some ((zero64 h.words).trans (decide_eq_true e))
      simp only [Input.cycle,selected,ite_eq_left e,ready,ite_eq_left w]
      refine through (path:=
        .block 23 [.load (v.s.q i%B),.load ((Wide.mu (v.s.q i)).1),.load ((Wide.mu (v.s.q i)).2),.load v.words]
        (.branch true (.block 4 [.load (L.inAddrs 0),.load (v.factor i)] .stop))) (d.code t) ?_
      exact path%[14,q,4,pair.1,pair.2,n,1,take,u.input 0,2,table e,rfl,rfl,kept% 15]
    · have take := congrArg some ((zero64 h.words).trans (decide_eq_false e))
      simp only [Input.cycle,selected,head,ite_eq_right e,ite_eq_left w]
      refine through (path:=
        .block 23 [.load (v.s.q i%B),.load ((Wide.mu (v.s.q i)).1),.load ((Wide.mu (v.s.q i)).2),.load v.words]
        (.branch false (.block 3 [.load (L.inAddrs 0)] .stop))) (d.code t) ?_
      exact path%[14,q,4,pair.1,pair.2,n,1,take,u.input 0,2,rfl,rfl,kept% 18]
  · by_cases e : v.words = 0
    · have take := congrArg some ((zero64 h.words).trans (decide_eq_true e))
      simp only [Input.cycle,selected,ite_eq_left e,ready,ite_eq_right (show v.s.width ≠ 4 by omega)]
      refine through (path:=
        .block 23 [.load (v.s.q i%B),.load ((Wide.mu (v.s.q i)).1),.load ((Wide.mu (v.s.q i)).2),.load v.words]
        (.branch true (.block 4 [.load (L.inAddrs 0),.load (v.factor i)] .stop))) (d.code t) ?_
      exact path%[14,q,4,pair.1,pair.2,n,1,take,u.input 0,2,table e,rfl,rfl,kept% 15]
    · have take := congrArg some ((zero64 h.words).trans (decide_eq_false e))
      simp only [Input.cycle,selected,head,ite_eq_right e,ite_eq_right (show v.s.width ≠ 4 by omega)]
      refine through (path:=
        .block 23 [.load (v.s.q i%B),.load ((Wide.mu (v.s.q i)).1),.load ((Wide.mu (v.s.q i)).2),.load v.words]
        (.branch false (.block 2 [.load (L.inAddrs 0)] .stop))) (d.code t) ?_
      exact path%[14,q,4,pair.1,pair.2,n,1,take,u.input 0,1,rfl,rfl,kept% 17]

end SigabaNeo.Lattices.GPU.Runtime.Scale
