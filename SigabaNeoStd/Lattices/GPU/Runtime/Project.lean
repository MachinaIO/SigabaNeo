import SigabaNeoStd.Lattices.GPU.Runtime.Fields
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeProject

namespace SigabaNeo.Lattices.GPU.Runtime.Project
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5200000

open Regs Reduction DoubleWord
local notation "B" => (2^64 : ℕ)
abbrev code := project_kernel.body

/-! CRT projection. The input-index list determines the destination order.
The two sides can use different word widths. -/

structure Input where
  s : Shape
  n : ℕ
  width : ℕ
  index : ℕ → ℕ
  x : ℕ → ℕ

namespace Input
def args (v : Input) := [v.n,v.width,inverse v.n] ++ List.ofFn fun j : Fin v.n => v.index j
def size (v : Input) := v.s.polys*v.n*v.s.degree
def k (v : Input) (i : ℕ) := v.index (i/v.s.degree%v.n)
def src (v : Input) (i : ℕ) :=
  (i/v.s.degree/v.n*v.s.limbs+v.k i)*v.s.degree+i%v.s.degree
def q (v : Input) (i : ℕ) := v.s.modulus (v.k i)
def value (v : Input) (i : ℕ) := v.s.atWord v.x (v.src i) % v.q i
def call (v : Input) : Invocation 1 :=
  ⟨v.size,v.s.params v.args,fun _ => v.s.matrix v.x,v.width,v.size,.empty,0⟩

def regs (v : Input) (L : PtxHeapLayout 1 1) (i : ℕ) : Bindings :=
  [(21,i),(28,v.size),(36,v.call.step),(37,L.inViewsDescAddr),(38,L.outViewsDescAddr),
   (7,L.paramsAddr),(8,inverse v.s.degree),(9,v.s.limbs),(14,inverse v.n),(25,v.s.degree),
   (27,v.n),(30,v.width),(31,plus (low v.s.limbs 3) 12)]

def cycle (v : Input) (L : PtxHeapLayout 1 1) : Cycle :=
  if v.s.width = 4 then ⟨38,217,101,95,v.regs L⟩
  else if v.width = 4 then ⟨106,217,160,148,v.regs L⟩ else ⟨162,217,216,200,v.regs L⟩

end Input

variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i : ℕ}

structure Valid (v : Input) : Prop where
  shape : v.s.Valid
  count : 0 < v.n
  selected : ∀ j < v.n, v.index j < v.s.limbs
  width : v.width = 4 ∨ v.width = 8
  limit : v.size < 2^62

theorem Valid.pos (h : Valid v) : 0 < v.size :=
  Nat.mul_pos (Nat.mul_pos h.shape.polys h.count) h.shape.degree

theorem Valid.small (h : Valid v) : v.n < B :=
  (Nat.le_mul_of_pos_left _ h.shape.polys).trans_lt
    ((Nat.le_mul_of_pos_right _ h.shape.degree).trans_lt (h.limit.trans (by decide : 2^62 < B)))

theorem Valid.wb (h : Valid v) : v.width < B := by rcases h.width with e|e <;> omega

theorem Valid.k (h : Valid v) (i : ℕ) : v.k i < v.s.limbs := h.selected _ (Nat.mod_lt _ h.count)

theorem Valid.range (h : Valid v) (hi : i < v.size) : v.src i < v.s.count := by
  rw [Shape.count,Shape.stride,Nat.mul_comm v.s.degree,← Nat.mul_assoc]
  exact Coord.pack (Coord.pack (Coord.unpack (Coord.unpack hi h.shape.degree) h.count)
    (h.k i)) (Nat.mod_lt _ h.shape.degree)

theorem size_eq (h : Valid v) :
    low (low (low v.s.cols v.s.rows) v.s.degree) v.n = v.call.work := by
  simp only [low_eq,Nat.mod_mul_mod]
  rw [Nat.mul_comm v.s.cols,Nat.mul_right_comm (v.s.rows*v.s.cols)]
  exact Nat.mod_eq_of_lt (h.limit.trans (by decide : 2^62 < B))

theorem valid (v : Input) (L : PtxHeapLayout 1 1) :
    (v.cycle L).Valid v.call code := by
  rw [Input.cycle]
  split
  · exact ⟨rfl,rfl,.inr rfl,fun _ => kept% 13⟩
  · split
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
  have limbs := u.header (j:=3) args rfl h.shape.small.2.2.2.1
  have cols := u.header (j:=1) args rfl h.shape.small.2.1
  have rows := u.header (j:=0) args rfl h.shape.small.1
  have degree := u.header (j:=2) args rfl h.shape.small.2.2.1
  have word := u.header (j:=4) args rfl h.shape.width_lt
  have inv := u.byScale (j:=2) args rfl (inverse_lt v.n)
  have n := u.byScale (j:=0) args rfl h.small
  have outWord := u.byOffset (j:=1) args rfl h.wb
  have ow := isFour h.wb
  have cmp := Regs.guard t (size_eq h) h.limit
  have w := isFour h.shape.width_lt
  have ix := congrArg some (Regs.index t)
  have count := congrArg some (size_eq h)
  have stride := congrArg some (Regs.step v.call)
  let reads : List Scalar.Access :=
    [.load L.paramsAddr,.load L.inViewsDescAddr,.load L.outViewsDescAddr,
     .load (inverse v.s.degree),.load v.s.limbs,.load (inverse v.n),.load v.s.cols,.load v.s.rows,
     .load v.s.degree,.load v.n]
  rw [Cycle.head]
  split
  · rename_i active
    have enter := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr active)))
    rw [Input.cycle]
    split
    · rename_i hw
      refine through (path:=.block 26 reads (.branch false
        (.block 9 [.load v.width,.load v.s.width] (.branch true .stop)))) (d.code t) ?_
      exact path%[p0,p1,p2,1,idg,limbs,4,inv,7,cols,rows,1,degree,1,n,2,enter,outWord,1,word,6,
        congrArg some (w.trans (decide_eq_true hw)),rfl,rfl,ix,count,stride,kept% 10]
    · rename_i hw
      have wide := congrArg some (w.trans (decide_eq_false hw))
      split
      · rename_i output
        refine through (path:=.block 26 reads (.branch false
          (.block 9 [.load v.width,.load v.s.width] (.branch false (.branch true (.block 1 []
          (.branch true .stop))))))) (d.code t) ?_
        exact path%[p0,p1,p2,1,idg,limbs,4,inv,7,cols,rows,1,degree,1,n,2,enter,outWord,1,word,6,
          wide,rfl,1,congrArg some (ow.trans (decide_eq_true output)),rfl,rfl,ix,count,stride,
          kept% 10]
      · rename_i output
        refine through (path:=.block 26 reads (.branch false
          (.block 9 [.load v.width,.load v.s.width] (.branch false (.branch true (.block 1 []
          (.branch false (.branch true .stop)))))))) (d.code t) ?_
        exact path%[p0,p1,p2,1,idg,limbs,4,inv,7,cols,rows,1,degree,1,n,2,enter,outWord,1,word,6,
          wide,rfl,1,congrArg some (ow.trans (decide_eq_false output)),rfl,rfl,rfl,ix,count,stride,
          kept% 10]
  · rename_i idle
    have leave := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    rw [show (v.cycle L).last = 217 by unfold Input.cycle;split <;> first | rfl | split <;> rfl]
    refine through (path:=.block 26 reads (.branch true .stop)) (d.code t) ?_
    exact path%[p0,p1,p2,1,idg,limbs,4,inv,7,cols,rows,1,degree,1,n,2,leave,rfl,rfl,True.intro]

def lookup (v : Input) (param i : ℕ) :=
  let x := divWord i v.s.degree (inverse v.s.degree)
  let rem := residual x v.n (inverse v.n)
  let top := plus (low v.s.limbs 3) 12
  let delta := IntOp.choose 0 (AluOp.apply (.neg 64) [v.n]) (IntOp.ltU 64 rem v.n)
  offset (plus param (scaled (plus (plus top rem) delta) 3)) 0

theorem lookup_eq (h : Valid v) (hi : i < v.size) (param : ℕ) :
    lookup v param i = offset param (8*(9+3*v.s.limbs+(3+i/v.s.degree%v.n))) := by
  have b := hi.trans (h.limit.trans (by decide : 2^62 < B))
  let x := i/v.s.degree
  let rem := residual x v.n (inverse v.n)
  let top := plus (low v.s.limbs 3) 12
  simp only [lookup,div_eq b h.shape.degree h.shape.small.2.2.1]
  rw [show plus top rem = plus rem top by rw [plus_eq,plus_eq,Nat.add_comm]]
  change offset (plus param (scaled (Coord.translatedRem x v.n top) 3)) 0 = _
  rw [Coord.translate_mod (Coord.top b _) h.count h.small]
  simp only [top,offset_eq,plus_eq,low_eq,scaled_eq (by decide : 3 ≤ 64),base,
    Nat.add_zero,Nat.mod_mod,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  congr 1;ring

def addr (v : Input) (i : ℕ) :=
  let x := divWord i v.s.degree (inverse v.s.degree)
  let p := divWord x v.n (inverse v.n)
  plus (low (plus (low p v.s.limbs) (v.k i)) v.s.degree)
    (modWord i v.s.degree (inverse v.s.degree))

theorem addr_eq (h : Valid v) (hi : i < v.size) : addr v i = v.src i := by
  have b := hi.trans (h.limit.trans (by decide : 2^62 < B))
  simp only [addr,div_eq b h.shape.degree h.shape.small.2.2.1,div_eq (Coord.top b _) h.count h.small,
    mod_eq b h.shape.degree h.shape.small.2.2.1,plus_eq,low_eq,Nat.mod_mul_mod,Nat.mod_add_mod]
  exact Nat.mod_eq_of_lt ((h.range hi).trans (h.shape.bound.trans (by decide : 2^62 < B)))

def word (v : Input) (i : ℕ) :=
  modWord (v.s.atWord v.x (v.src i)) (v.q i%B) (Barrett.reciprocal (v.q i)/B)

theorem word_eq (h : Valid v) (i : ℕ) : word v i = v.value i := by
  have lim := h.shape.moduli _ (h.k i)
  exact reduce_eq (h.shape.at_lt v.x _) (lt_of_lt_of_le (by decide : 0 < 2) lim.1)
    (lim.2.trans h.shape.limit)

theorem body (h : Valid v) (d : Device v.call P L code) (hi : i < v.size)
    (r : Accesses P.init M R) (own : ∀ l, bytes 6 (v.width*i) v.width l → W l) :
    Through P t R W M ((v.cycle L).body i) (Word.put M 6 (v.width*i) v.width (word v i))
      ((v.cycle L).test v.call (plus i v.call.step)) := by
  have u := source (d.io t) r
  let after := Word.put M 6 (v.width*i) v.width (word v i)
  have args : v.call.params = v.s.params v.args := rfl
  have which : v.args[3+i/v.s.degree%v.n]? = some (v.k i) := by
    rw [Input.args,List.getElem?_append_right (by simp),List.getElem?_ofFn]
    simp [Input.k,Nat.mod_lt _ h.count]
  have ind := move (u.arg args which ((h.k i).trans h.shape.small.2.2.2.1))
    (lookup_eq h hi L.paramsAddr)
  have read (j : ℕ) (w : v.s.width = 2^j) (b : j ≤ 3) :=
    move (u.readAt (v:=v.s.matrix v.x) 0 rfl (h.range hi) w b)
      (congrArg (fun k => IntOp.ptr (L.inAddrs 0) k j) (addr_eq h hi))
  have inv := u.mu args (h.k i) rfl
  have q := u.field args (h.k i) rfl
  have save (j : ℕ) (w : v.width = 2^j) (b : j = 2 ∨ j = 3) :=
    storeAt (d.io t) hi w b own (sp:=.sp .global) (.inr rfl) M (word v i)
  rcases h.shape.width with w|w <;> rcases h.width with k|k
  · rw [Input.cycle,ite_eq_left w]
    have put := save 2 k (.inl rfl)
    have flag := congrArg some ((isFour h.wb).trans (decide_eq_true k))
    refine through (path:=
      .block 48 [.load (v.k i),.load (L.inAddrs 0),.load (v.s.atWord v.x (v.src i)),.load (Barrett.reciprocal (v.q i)/B),.load (v.q i%B)]
      (.branch true (.block 5 [.load (L.outAddrs 0),.store after] (.branch true (.block 2 []
      .stop))))) (d.code t) ?_
    exact path%[21,ind,6,u.input 0,3,read 2 w (by decide),6,inv,1,q,6,flag,u.output,3,put,rfl,2,
      rfl,rfl,kept% 14]
  · rw [Input.cycle,ite_eq_left w]
    have put := save 3 k (.inr rfl)
    have flag := congrArg some ((isFour h.wb).trans (decide_eq_false (by omega)))
    refine through (path:=
      .block 48 [.load (v.k i),.load (L.inAddrs 0),.load (v.s.atWord v.x (v.src i)),.load (Barrett.reciprocal (v.q i)/B),.load (v.q i%B)]
      (.branch false (.branch true (.block 7 [.load (L.outAddrs 0),.store after]
      .stop)))) (d.code t) ?_
    exact path%[21,ind,6,u.input 0,3,read 2 w (by decide),6,inv,1,q,6,flag,rfl,u.output,3,put,2,
      rfl,rfl,kept% 14]
  · rw [Input.cycle,ite_eq_right (by omega),ite_eq_left k]
    have put := save 2 k (.inl rfl)
    refine through (path:=
      .block 54 [.load (v.k i),.load (L.inAddrs 0),.load (Barrett.reciprocal (v.q i)/B),.load (v.s.atWord v.x (v.src i)),.load (v.q i%B),.load (L.outAddrs 0),.store after]
      .stop) (d.code t) ?_
    exact path%[21,ind,6,u.input 0,9,inv,read 3 w (by decide),1,q,5,u.output,3,put,2,rfl,rfl,
      kept% 14]
  · rw [Input.cycle,ite_eq_right (by omega),ite_eq_right (by omega)]
    have put := save 3 k (.inr rfl)
    refine through (path:=
      .block 54 [.load (v.k i),.load (L.inAddrs 0),.load (Barrett.reciprocal (v.q i)/B),.load (v.s.atWord v.x (v.src i)),.load (v.q i%B),.load (L.outAddrs 0),.store after]
      .stop) (d.code t) ?_
    exact path%[21,ind,6,u.input 0,9,inv,read 3 w (by decide),1,q,5,u.output,3,put,2,rfl,rfl,
      kept% 14]

theorem correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    v.call.Correct projectArt v.value := by
  refine Invocation.certify (ntt:=false) project_ptx_decoded
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ rfl h.pos fits ?_
  intro P L d
  exact Cycle.linear d rfl (valid v L) h.pos h.limit rfl (fun i _ => word_eq h i)
    (fun _ _ _ => boot h d) (fun _ _ hi _ _ _ => body h d hi)

end SigabaNeo.Lattices.GPU.Runtime.Project
