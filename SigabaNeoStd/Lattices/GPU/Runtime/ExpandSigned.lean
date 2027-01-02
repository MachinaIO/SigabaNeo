import SigabaNeoStd.Lattices.GPU.Runtime.Signed
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeExpandSigned

namespace SigabaNeo.Lattices.GPU.Runtime.ExpandSigned
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4600000

open Regs Reduction DoubleWord
local notation "B" => (2^64 : ℕ)
abbrev code := expandSigned_kernel.body

/-! Expand a signed coefficient vector, shared across moduli or supplied
per tower, into its CRT residues. -/
structure Input where
  s : Shape
  perLimb : Bool
  x : ℕ → ℕ

namespace Input
def args (v : Input) := [v.perLimb.toNat]
def data (v : Input) : Buffer :=
  ⟨8,if v.perLimb then v.s.count else v.s.polys*v.s.degree,v.x⟩
def pos (v : Input) (i : ℕ) := i/v.s.stride*v.s.degree+i%v.s.degree
def index (v : Input) (i : ℕ) := if v.perLimb then i else v.pos i
def xAt (v : Input) (i : ℕ) := v.data.get (v.index i)
def value (v : Input) (i : ℕ) := signed (v.xAt i) (v.s.q i)
def call (v : Input) : Invocation 1 :=
  ⟨v.s.count,v.s.params v.args,fun _ => v.data,v.s.width,v.s.count,.empty,0⟩

def regs (v : Input) (L : PtxHeapLayout 1 1) (i : ℕ) : Bindings :=
  [(23,i),(27,v.s.count),(33,v.call.step),(12,v.s.stride),(7,L.paramsAddr),
   (8,inverse v.s.degree),(9,inverse v.s.limbs),(10,v.s.limbs),(11,v.s.degree),
   (13,inverse v.s.stride),(16,tailAddr L.paramsAddr v.s.limbs),
   (34,L.outViewsDescAddr),(35,L.inViewsDescAddr)]

def cycle (v : Input) (L : PtxHeapLayout 1 1) : Cycle :=
  if v.s.width = 4 then ⟨35,182,107,99,v.regs L⟩ else ⟨109,182,181,163,v.regs L⟩

end Input

variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i : ℕ}

structure Valid (v : Input) : Prop where
  shape : v.s.Valid

theorem Valid.pos (h : Valid v) : 0 < v.s.count := h.shape.count
theorem Valid.limit (h : Valid v) : v.s.count < 2^62 := h.shape.bound
theorem size_eq (h : Valid v) : low (low v.s.cols v.s.rows) (low v.s.degree v.s.limbs) =
    v.call.work := Regs.product h.shape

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
      refine through (path:=.block 25 reads (.branch false (.block 7 [.load v.s.width]
        (.branch true .stop)))) (d.code t) ?_
      exact path%[p0,p1,p2,1,idg,il,limbs,degree,1,isx,10,cols,rows,3,enter,word,6,
        congrArg some (w.trans (decide_eq_true hw)),rfl,rfl,ix,count,stride,len,kept% 9]
    · rename_i hw
      refine through (path:=.block 25 reads (.branch false (.block 7 [.load v.s.width]
        (.branch false (.branch true .stop))))) (d.code t) ?_
      exact path%[p0,p1,p2,1,idg,il,limbs,degree,1,isx,10,cols,rows,3,enter,word,6,
        congrArg some (w.trans (decide_eq_false hw)),rfl,rfl,rfl,ix,count,stride,len,kept% 9]
  · rename_i idle
    have leave := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    rw [show (v.cycle L).last = 182 by unfold Input.cycle;split <;> rfl]
    refine through (path:=.block 25 reads (.branch true .stop)) (d.code t) ?_
    exact path%[p0,p1,p2,1,idg,il,limbs,degree,1,isx,10,cols,rows,3,leave,rfl,rfl,True.intro]

def raw (s : Shape) (i : ℕ) :=
  plus (remAdd i s.degree) (low (divWord i s.stride (inverse s.stride)) s.degree)

theorem range (h : Valid v) (hi : i < v.s.count) : v.pos i < v.s.polys*v.s.degree :=
  Coord.pack (Coord.unpack hi h.shape.stride) (Nat.mod_lt _ h.shape.degree)

theorem raw_eq (h : Valid v) (hi : i < v.s.count) : raw v.s i = v.pos i := by
  have b := hi.trans (h.limit.trans (by decide : 2^62 < B))
  rw [raw,remAdd_eq b h.shape.degree h.shape.small.2.2.1,
    div_eq b h.shape.stride h.shape.small.2.2.2.2.1,Coord.plus_low]
  exact Nat.mod_eq_of_lt ((range h hi).trans_le
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h.shape.limbs)) |>.trans
      (h.limit.trans (by decide : 2^62 < B)))

theorem index_lt (h : Valid v) (hi : i < v.s.count) : v.index i < v.data.count := by
  simp only [Input.data,Input.index]
  split
  · exact hi
  · exact range h hi

def atInput (v : Input) (L : PtxHeapLayout 1 1) (i : ℕ) :=
  if v.s.width = 4 then point 55 ((38,v.index i)::v.regs L i)
  else point 129 ((102,v.index i)::v.regs L i)

theorem locate (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) :
    Through P t R W M ((v.cycle L).body i) M (atInput v L i) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have lim : v.perLimb.toNat < B := by cases v.perLimb <;> decide
  have arg := move (u.fixed (j:=0) args rfl lim) (tailAddr_eq L.paramsAddr v.s.limbs 0)
  have w := zero64 lim
  have e := raw_eq h hi
  rcases h.shape.width with width|width
  · simp only [Input.cycle,atInput,ite_eq_left width]
    by_cases l : v.perLimb = true
    · have no := congrArg some (w.trans (decide_eq_false (by simp [l])))
      have k : i = v.index i := (ite_eq_left l).symm
      refine through (path:=.block 3 [.load v.perLimb.toNat] (.branch false (.branch true
        .stop))) (d.code t) ?_
      exact path%[arg,2,no,rfl,rfl,rfl,congrArg some k,kept% 13]
    · have yes := congrArg some (w.trans (decide_eq_true (by simp [Bool.eq_false_iff.mpr l])))
      have k : raw v.s i = v.index i := e.trans (ite_eq_right l).symm
      refine through (path:=.block 3 [.load v.perLimb.toNat] (.branch true (.block 15 []
        .stop))) (d.code t) ?_
      exact path%[arg,2,yes,15,rfl,rfl,congrArg some k,kept% 13]
  · simp only [Input.cycle,atInput,ite_eq_right (show v.s.width ≠ 4 by omega)]
    by_cases l : v.perLimb = true
    · have no := congrArg some (w.trans (decide_eq_false (by simp [l])))
      have k : i = v.index i := (ite_eq_left l).symm
      refine through (path:=.block 3 [.load v.perLimb.toNat] (.branch false (.branch true
        .stop))) (d.code t) ?_
      exact path%[arg,2,no,rfl,rfl,rfl,congrArg some k,kept% 13]
    · have yes := congrArg some (w.trans (decide_eq_true (by simp [Bool.eq_false_iff.mpr l])))
      have k : raw v.s i = v.index i := e.trans (ite_eq_right l).symm
      refine through (path:=.block 3 [.load v.perLimb.toNat] (.branch true (.block 15 []
        .stop))) (d.code t) ?_
      exact path%[arg,2,yes,15,rfl,rfl,congrArg some k,kept% 13]

def word (v : Input) (i : ℕ) :=
  if 2^63 ≤ v.xAt i then negWord (norm (neg64 (v.xAt i)) (v.s.q i)) (v.s.q i%B)
  else norm (v.xAt i) (v.s.q i)

theorem word_eq (h : Valid v) (i : ℕ) : word v i = v.value i := by
  have b : v.xAt i < B := v.data.fits _
  have q := h.shape.q i
  unfold word
  split
  · exact signed_neg b q.1 q.2 ‹_›
  · exact signed_pos b q.1 q.2 ‹_›

theorem body (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (own : ∀ l, bytes 6 (v.s.width*i) v.s.width l → W l) :
    Through P t R W M ((v.cycle L).body i) (Word.put M 6 (v.s.width*i) v.s.width (word v i))
      ((v.cycle L).test v.call (plus i v.call.step)) := by
  have u := source (d.io t) r
  let after := Word.put M 6 (v.s.width*i) v.s.width (word v i)
  have args : v.call.params = v.s.params v.args := rfl
  have b := hi.trans (h.limit.trans (by decide : 2^62 < B))
  have q := u.modulus args h.shape b
  have inv := u.reciprocal args h.shape b
  have read := u.readAt (v:=v.data) 0 rfl (index_lt h hi) (j:=3) rfl (by decide)
  have sg := sign_eq (show v.xAt i < B from v.data.fits _)
  refine (locate h d hi r).chain ?_
  rcases h.shape.width with width|width
  · simp only [Input.cycle,atInput,ite_eq_left width]
    have put := storeAt (d.io t) hi (j:=2) width (.inl rfl) own
      (sp:=.sp .global) (.inr rfl) M (word v i)
    by_cases neg : 2^63 ≤ v.xAt i
    · have take := congrArg some (sg.trans (decide_eq_true neg))
      simp only [word,ite_eq_left neg] at put
      refine through (path:=
        .block 28 [.load (L.outAddrs 0),.load (L.inAddrs 0),.load (v.s.q i%B),.load (Barrett.reciprocal (v.s.q i)/B),.load (v.xAt i)]
        (.branch true (.block 16 [.store after] .stop))) (d.code t) ?_
      unfold after
      simp only [word,ite_eq_left neg]
      exact path%[4,u.output,u.input 0,14,q,4,inv,read,1,take,13,put,2,rfl,rfl,kept% 14]
    · have take := congrArg some (sg.trans (decide_eq_false neg))
      simp only [word,ite_eq_right neg] at put
      refine through (path:=
        .block 28 [.load (L.outAddrs 0),.load (L.inAddrs 0),.load (v.s.q i%B),.load (Barrett.reciprocal (v.s.q i)/B),.load (v.xAt i)]
        (.branch false (.block 6 [] (.branch true (.block 6 [.store after] .stop))))) (d.code t) ?_
      unfold after
      simp only [word,ite_eq_right neg]
      exact path%[4,u.output,u.input 0,14,q,4,inv,read,1,take,6,rfl,3,put,2,rfl,rfl,kept% 14]
  · simp only [Input.cycle,atInput,ite_eq_right (show v.s.width ≠ 4 by omega)]
    have put := storeAt (d.io t) hi (j:=3) width (.inr rfl) own
      (sp:=.sp .global) (.inr rfl) M (word v i)
    by_cases neg : 2^63 ≤ v.xAt i
    · have take := congrArg some (sg.trans (decide_eq_true neg))
      simp only [word,ite_eq_left neg] at put
      refine through (path:=
        .block 28 [.load (L.outAddrs 0),.load (L.inAddrs 0),.load (v.s.q i%B),.load (Barrett.reciprocal (v.s.q i)/B),.load (v.xAt i)]
        (.branch true (.block 16 [.store after] .stop))) (d.code t) ?_
      unfold after
      simp only [word,ite_eq_left neg]
      exact path%[4,u.output,u.input 0,14,q,4,inv,read,1,take,13,put,2,rfl,rfl,kept% 14]
    · have take := congrArg some (sg.trans (decide_eq_false neg))
      simp only [word,ite_eq_right neg] at put
      refine through (path:=
        .block 28 [.load (L.outAddrs 0),.load (L.inAddrs 0),.load (v.s.q i%B),.load (Barrett.reciprocal (v.s.q i)/B),.load (v.xAt i)]
        (.branch false (.block 6 [] (.branch true (.block 6 [.store after] .stop))))) (d.code t) ?_
      unfold after
      simp only [word,ite_eq_right neg]
      exact path%[4,u.output,u.input 0,14,q,4,inv,read,1,take,6,rfl,3,put,2,rfl,rfl,kept% 14]

theorem correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    v.call.Correct expandSignedArt v.value := by
  refine Invocation.certify (ntt:=false) expandSigned_ptx_decoded
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ rfl h.pos fits ?_
  intro P L d
  exact Cycle.linear d rfl (valid v L) h.pos h.limit rfl (fun i _ => word_eq h i)
    (fun _ _ _ => boot h d) (fun _ _ hi _ _ _ => body h d hi)

end SigabaNeo.Lattices.GPU.Runtime.ExpandSigned
