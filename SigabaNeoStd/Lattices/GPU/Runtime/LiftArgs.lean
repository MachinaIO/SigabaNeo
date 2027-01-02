import SigabaNeoStd.Lattices.GPU.Runtime.Transfers
import SigabaNeoStd.Lattices.GPU.Runtime.Multiword
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeLiftToConstPoly

namespace SigabaNeo.Lattices.GPU.Runtime.Lift
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5300000

open Regs Reduction DoubleWord
local notation "B" => (2^64 : ℕ)
abbrev code := liftToConstPoly_kernel.body

/-! Signed, unsigned and sign-and-magnitude inputs to a constant polynomial.
A scalar may be shared by all polynomials or supplied once per polynomial. -/
open BitOps

structure Input where
  s : Shape
  perPoly : Bool
  asSigned : Bool
  eval : Bool
  words : ℕ
  x : ℕ → ℕ

namespace Input
def args (v : Input) := [v.perPoly.toNat,v.asSigned.toNat,v.eval.toNat,v.words]
def n (v : Input) := if v.perPoly then v.s.polys else 1
def data (v : Input) : Buffer := ⟨8,v.n*(v.words+1),v.x⟩
def index (v : Input) (i : ℕ) := if v.perPoly then i/v.s.stride else 0
def start (v : Input) (i : ℕ) := v.index i*(v.words+1)
def raw (v : Input) (i : ℕ) := v.data.get (v.index i)
def scalar (v : Input) (i : ℕ) :=
  if v.words = 0 then
    if v.asSigned then signed (v.raw i) (v.s.q i) else v.raw i % v.s.q i
  else Multiword.residue v.data (v.start i) v.words (v.s.q i)
def value (v : Input) (i : ℕ) :=
  if i%v.s.degree = 0 ∨ v.eval then v.scalar i else 0

def call (v : Input) : Invocation 1 :=
  ⟨v.s.count,v.s.params v.args,fun _ => v.data,v.s.width,v.s.count,.empty,0⟩

def regs (v : Input) (L : PtxHeapLayout 1 1) (i : ℕ) : Bindings :=
  [(20,i),(24,v.s.count),(34,v.call.step),(12,v.s.stride),(7,L.paramsAddr),
   (8,inverse v.s.degree),(9,inverse v.s.limbs),(10,v.s.limbs),(11,v.s.degree),
   (13,inverse v.s.stride),(28,tailAddr L.paramsAddr v.s.limbs),
   (29,L.inViewsDescAddr),(35,L.outViewsDescAddr)]

def cycle (v : Input) (L : PtxHeapLayout 1 1) : Cycle :=
  if v.s.width = 4 then ⟨35,392,213,179,v.regs L⟩ else ⟨215,392,391,321,v.regs L⟩

end Input

variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i : ℕ}

structure Valid (v : Input) : Prop where
  shape : v.s.Valid
  extent : v.data.count < B

theorem Valid.pos (h : Valid v) : 0 < v.s.count := h.shape.count
theorem Valid.limit (h : Valid v) : v.s.count < 2^62 := h.shape.bound
theorem size_eq (h : Valid v) : low (low v.s.cols v.s.rows) (low v.s.degree v.s.limbs) =
    v.call.work := Regs.product h.shape

theorem Valid.index (h : Valid v) (hi : i < v.s.count) : v.index i < v.n := by
  simp only [Input.index,Input.n]
  split
  · exact Coord.unpack hi h.shape.stride
  · decide

theorem Valid.posN (h : Valid v) : 0 < v.n := by
  unfold Input.n;split
  · exact h.shape.polys
  · decide

theorem Valid.words (h : Valid v) : v.words < B :=
  (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left _ h.posN) |>.trans h.extent

theorem Valid.get (h : Valid v) (hi : i < v.s.count) : v.index i < v.data.count :=
  (h.index hi).trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem Valid.range (h : Valid v) (hi : i < v.s.count) {b : ℕ} (hb : b ≤ v.words) :
    v.start i+b < v.data.count := Coord.pack (h.index hi) (Nat.lt_succ_of_le hb)

theorem Valid.small (h : Valid v) (hi : i < v.s.count) : v.start i < B := by
  simpa using (h.range hi (Nat.zero_le _)).trans h.extent

theorem Valid.reduced (h : Valid v) (i : ℕ) : v.scalar i < v.s.q i := by
  have q := (h.shape.q i).1
  rw [Input.scalar]
  split
  · split
    · exact signed_lt q _
    · exact Nat.mod_lt _ q
  · exact Multiword.below _ _ _ q

theorem valid (v : Input) (L : PtxHeapLayout 1 1) :
    (v.cycle L).Valid v.call code := by
  rw [Input.cycle]
  split
  · exact ⟨rfl,rfl,.inr rfl,fun _ => kept% 13⟩
  · exact ⟨rfl,rfl,.inl rfl,fun _ => kept% 13⟩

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
  have degree := u.header (j:=2) args rfl h.shape.small.2.2.1
  have isx := u.header (j:=8) args rfl (inverse_lt v.s.stride)
  have cols := u.header (j:=1) args rfl h.shape.small.2.1
  have rows := u.header (j:=0) args rfl h.shape.small.1
  have word := u.header (j:=4) args rfl h.shape.width_lt
  have len := congrArg some (Regs.stride h.shape)
  have cmp := Regs.guard t (size_eq h) h.limit
  have w := isFour h.shape.width_lt
  have ix := congrArg some (Regs.index t)
  have count := congrArg some (size_eq h)
  have stride := congrArg some (Regs.step v.call)
  let reads : List Scalar.Access :=
    [.load L.paramsAddr,.load L.inViewsDescAddr,.load L.outViewsDescAddr,
     .load (inverse v.s.degree),.load (inverse v.s.limbs),.load v.s.limbs,.load v.s.degree,
     .load (inverse v.s.stride),.load v.s.cols,.load v.s.rows]
  rw [Cycle.head]
  split
  · rename_i active
    have enter := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr active)))
    rw [Input.cycle]
    split
    · rename_i hw
      refine through (path:=.block 22 reads (.branch false (.block 10 [.load v.s.width]
        (.branch true .stop)))) (d.code t) ?_
      exact path%[p0,p1,p2,1,idg,il,limbs,degree,1,isx,7,cols,rows,3,enter,4,word,5,
        congrArg some (w.trans (decide_eq_true hw)),rfl,rfl,ix,count,stride,len,kept% 9]
    · rename_i hw
      refine through (path:=.block 22 reads (.branch false (.block 10 [.load v.s.width]
        (.branch false (.branch true .stop))))) (d.code t) ?_
      exact path%[p0,p1,p2,1,idg,il,limbs,degree,1,isx,7,cols,rows,3,enter,4,word,5,
        congrArg some (w.trans (decide_eq_false hw)),rfl,rfl,rfl,ix,count,stride,len,kept% 9]
  · rename_i idle
    have leave := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    rw [show (v.cycle L).last = 392 by unfold Input.cycle;split <;> rfl]
    refine through (path:=.block 22 reads (.branch true .stop)) (d.code t) ?_
    exact path%[p0,p1,p2,1,idg,il,limbs,degree,1,isx,7,cols,rows,3,leave,rfl,rfl,True.intro]

def indexed (v : Input) (L : PtxHeapLayout 1 1) (i : ℕ) :=
  let q := v.s.q i
  let a := pairAddr L.paramsAddr v.s.limbs (limbRaw v.s i)
  if v.s.width = 4 then point 65 ([(47,v.index i),(51,q%B),(56,(Wide.mu q).2),(55,a)] ++ v.regs L i)
  else point 245 ([(191,v.index i),(195,q%B),(200,(Wide.mu q).2),(199,a)] ++ v.regs L i)

theorem locate (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) :
    Through P t R W M ((v.cycle L).body i) M (indexed v L i) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have b := hi.trans (h.limit.trans (by decide : 2^62 < B))
  have q := u.modulus args h.shape b
  have pair := u.pair args (h.shape.limb i) (Regs.limb h.shape b)
  have arg := u.viaTail (j:=0) args rfl (bool_lt v.perPoly)
  have eq := div_eq b h.shape.stride h.shape.small.2.2.2.2.1
  rcases h.shape.width with w|w
  · simp only [Input.cycle,indexed,ite_eq_left w]
    cases e : v.perPoly
    · have shared := congrArg some ((flag v.perPoly).trans (decide_eq_true e))
      have idx := congrArg some (show 0 = v.index i by
        simp [Input.index,e])
      refine through (path:=
        .block 23 [.load (v.s.q i%B),.load ((Wide.mu (v.s.q i)).2),.load v.perPoly.toNat]
        (.branch true .stop)) (d.code t) ?_
      exact path%[15,q,4,pair.2,arg,1,shared,rfl,rfl,idx,kept% 16]
    · have shared := congrArg some ((flag v.perPoly).trans (decide_eq_false (by simp [e])))
      have idx := congrArg some (show divWord i v.s.stride (inverse v.s.stride) = v.index i by
        simp [Input.index,e,eq])
      refine through (path:=
        .block 23 [.load (v.s.q i%B),.load ((Wide.mu (v.s.q i)).2),.load v.perPoly.toNat]
        (.branch false (.block 6 [] .stop))) (d.code t) ?_
      exact path%[15,q,4,pair.2,arg,1,shared,6,rfl,rfl,idx,kept% 16]
  · simp only [Input.cycle,indexed,ite_eq_right (show v.s.width ≠ 4 by omega)]
    cases e : v.perPoly
    · have shared := congrArg some ((flag v.perPoly).trans (decide_eq_true e))
      have idx := congrArg some (show 0 = v.index i by
        simp [Input.index,e])
      refine through (path:=
        .block 23 [.load (v.s.q i%B),.load ((Wide.mu (v.s.q i)).2),.load v.perPoly.toNat]
        (.branch true .stop)) (d.code t) ?_
      exact path%[15,q,4,pair.2,arg,1,shared,rfl,rfl,idx,kept% 16]
    · have shared := congrArg some ((flag v.perPoly).trans (decide_eq_false (by simp [e])))
      have idx := congrArg some (show divWord i v.s.stride (inverse v.s.stride) = v.index i by
        simp [Input.index,e,eq])
      refine through (path:=
        .block 23 [.load (v.s.q i%B),.load ((Wide.mu (v.s.q i)).2),.load v.perPoly.toNat]
        (.branch false (.block 6 [] .stop))) (d.code t) ?_
      exact path%[15,q,4,pair.2,arg,1,shared,6,rfl,rfl,idx,kept% 16]

def ready (v : Input) (L : PtxHeapLayout 1 1) (i : ℕ) :=
  if v.s.width = 4 then point 195 ((72,v.scalar i)::v.regs L i)
  else point 374 ((216,v.scalar i)::v.regs L i)

def one (v : Input) (L : PtxHeapLayout 1 1) (i : ℕ) :=
  let q := v.s.q i
  if v.s.width = 4 then point 166 ([(68,v.raw i),(51,q%B),(56,(Wide.mu q).2)] ++ v.regs L i)
  else point 345 ([(212,v.raw i),(195,q%B),(200,(Wide.mu q).2)] ++ v.regs L i)

def ptr (v : Input) (L : PtxHeapLayout 1 1) (i b : ℕ) :=
  plus (L.inAddrs 0) (scaled (v.start i+b) 3)

def head (v : Input) (L : PtxHeapLayout 1 1) (i b x : ℕ) :=
  let q := v.s.q i
  if v.s.width = 4 then
    let rs := [(72,x),(74,v.start i),(65,L.inAddrs 0),(51,q%B),(71,(Wide.mu q).1),
      (56,(Wide.mu q).2)] ++ v.regs L i
    if b = 0 then point 157 rs else point 80 ([(69,b),(77,ptr v L i b)] ++ rs)
  else
    let rs := [(216,x),(218,v.start i),(209,L.inAddrs 0),(195,q%B),(215,(Wide.mu q).1),
      (200,(Wide.mu q).2)] ++ v.regs L i
    if b = 0 then point 336 rs else point 257 ((213,b)::rs)

def selected (v : Input) (L : PtxHeapLayout 1 1) (i : ℕ) :=
  if v.words = 0 then one v L i else head v L i v.words 0

theorem start_eq (h : Valid v) (hi : i < v.s.count) :
    low (plus v.words 1) (v.index i) = v.start i := by
  rw [low_eq,plus_eq,Nat.mod_mul_mod,Nat.mul_comm]
  exact Nat.mod_eq_of_lt (h.small hi)

theorem address_eq (h : Valid v) (hi : i < v.s.count) {b : ℕ} (hb : b ≤ v.words) :
    plus b (v.start i) = v.start i+b := by
  rw [plus_eq,Nat.add_comm,Nat.mod_eq_of_lt ((h.range hi hb).trans h.extent)]

theorem fetch (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) :
    Through P t R W M (indexed v L i) M (selected v L i) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have b := hi.trans (h.limit.trans (by decide : 2^62 < B))
  have pair := u.pair args (h.shape.limb i) (Regs.limb h.shape b)
  have read := u.readAt (v:=v.data) 0 rfl (h.get hi) (j:=3) rfl (by decide)
  have size := u.viaTail (j:=3) args rfl h.words
  have start := congrArg some (start_eq h hi)
  have loc := congrArg some
    (show plus (L.inAddrs 0) (scaled (plus v.words (low (plus v.words 1) (v.index i))) 3) =
      ptr v L i v.words by rw [start_eq h hi,address_eq h hi le_rfl];rfl)
  rcases h.shape.width with w|w
  · by_cases z : v.words = 0
    · have take := congrArg some ((zero64 h.words).trans (decide_eq_true z))
      simp only [indexed,selected,one,ite_eq_left z,
        ite_eq_left w]
      refine through (path:=.block 7 [.load (L.inAddrs 0),.load (v.raw i),.load v.words]
        (.branch true .stop)) (d.code t) ?_
      exact path%[u.input 0,3,read,size,1,take,rfl,rfl,kept% 16]
    · have take := congrArg some ((zero64 h.words).trans (decide_eq_false z))
      simp only [indexed,selected,head,ite_eq_right z,
        ite_eq_left w]
      refine through (path:=.block 7 [.load (L.inAddrs 0),.load (v.raw i),.load v.words]
        (.branch false (.block 7 [.load ((Wide.mu (v.s.q i)).1)] .stop))) (d.code t) ?_
      exact path%[u.input 0,3,read,size,1,take,pair.1,6,rfl,rfl,rfl,loc,rfl,start,kept% 17]
  · by_cases z : v.words = 0
    · have take := congrArg some ((zero64 h.words).trans (decide_eq_true z))
      simp only [indexed,selected,one,ite_eq_left z,
        ite_eq_right (show v.s.width ≠ 4 by omega)]
      refine through (path:=.block 7 [.load (L.inAddrs 0),.load (v.raw i),.load v.words]
        (.branch true .stop)) (d.code t) ?_
      exact path%[u.input 0,3,read,size,1,take,rfl,rfl,kept% 16]
    · have take := congrArg some ((zero64 h.words).trans (decide_eq_false z))
      simp only [indexed,selected,head,ite_eq_right z,
        ite_eq_right (show v.s.width ≠ 4 by omega)]
      refine through (path:=.block 7 [.load (L.inAddrs 0),.load (v.raw i),.load v.words]
        (.branch false (.block 4 [.load ((Wide.mu (v.s.q i)).1)] .stop))) (d.code t) ?_
      exact path%[u.input 0,3,read,size,1,take,pair.1,3,rfl,rfl,rfl,rfl,start,kept% 17]

end SigabaNeo.Lattices.GPU.Runtime.Lift
