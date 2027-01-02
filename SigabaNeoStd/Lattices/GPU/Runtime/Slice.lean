import SigabaNeoStd.Lattices.GPU.Runtime.Coordinates
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeSlice

namespace SigabaNeo.Lattices.GPU.Runtime.Slice
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000

/-! Slice a rectangle and coefficient interval in every selected CRT tower. -/
open Regs Reduction DoubleWord
local notation "B" => (2^64 : ℕ)
abbrev code := slice_kernel.body

structure Input where
  s : Shape
  row : ℕ
  col : ℕ
  h : ℕ
  w : ℕ
  start : ℕ
  len : ℕ
  x : ℕ → ℕ

namespace Input

def args (v : Input) := [v.row,v.col,v.h,v.w,v.start,v.len,inverse v.w,inverse v.len]
def size (v : Input) := v.h*v.w*v.s.limbs*v.len
def src (v : Input) (i : ℕ) :=
  let u := i/v.len
  let poly := u/v.s.limbs
  let lin := (v.row+poly/v.w)*v.s.cols+(v.col+poly%v.w)
  (lin*v.s.limbs+u%v.s.limbs)*v.s.degree+(v.start+i%v.len)
def value (v : Input) (i : ℕ) := v.s.atWord v.x (v.src i)
def call (v : Input) : Invocation 1 :=
  ⟨v.size,v.s.params v.args,fun _ => v.s.matrix v.x,v.s.width,v.size,.empty,0⟩

def regs (v : Input) (L : PtxHeapLayout 1 1) (i : ℕ) : Bindings :=
  [(25,i),(31,v.size),(37,v.call.step),(38,L.inViewsDescAddr),(39,L.outViewsDescAddr),
   (8,v.s.cols),(9,v.s.degree),(10,inverse v.s.limbs),(11,v.s.limbs),(14,v.row),(15,v.col),
   (16,v.start),(17,inverse v.w),(18,inverse v.len),(28,v.w),(30,v.len)]

def cycle (v : Input) (L : PtxHeapLayout 1 1) : Cycle :=
  if v.s.width = 4 then ⟨39,140,88,86,v.regs L⟩ else ⟨90,140,139,133,v.regs L⟩

end Input

variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i : ℕ}

structure Valid (v : Input) : Prop where
  shape : v.s.Valid
  height : 0 < v.h
  width : 0 < v.w
  length : 0 < v.len
  rows : v.row+v.h ≤ v.s.rows
  cols : v.col+v.w ≤ v.s.cols
  coeffs : v.start+v.len ≤ v.s.degree

theorem Valid.pos (h : Valid v) : 0 < v.size :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h.height h.width) h.shape.limbs) h.length

theorem Valid.limit (h : Valid v) : v.size < 2^62 := by
  apply lt_of_le_of_lt _ h.shape.bound
  rw [Shape.count,Shape.stride,Nat.mul_comm v.s.degree,← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    ((Nat.le_add_left ..).trans h.rows) ((Nat.le_add_left ..).trans h.cols)))
    ((Nat.le_add_left ..).trans h.coeffs)

theorem Valid.range (h : Valid v) (hi : i < v.size) : v.src i < v.s.count := by
  have p := Coord.unpack (Coord.unpack (Coord.unpack hi h.length) h.shape.limbs) h.width
  rw [Shape.count,Shape.stride,Nat.mul_comm v.s.degree,← Nat.mul_assoc]
  exact Coord.pack (Coord.pack (Coord.pack ((Nat.add_lt_add_left p _).trans_le h.rows)
    ((Nat.add_lt_add_left (Nat.mod_lt _ h.width) _).trans_le h.cols))
    (Nat.mod_lt _ h.shape.limbs))
    ((Nat.add_lt_add_left (Nat.mod_lt _ h.length) _).trans_le h.coeffs)

theorem size_eq (h : Valid v) :
    low (low (low v.h v.s.limbs) v.w) v.len = v.call.work := by
  simp only [low_eq,Nat.mod_mul_mod]
  rw [Nat.mul_right_comm v.h]
  exact Nat.mod_eq_of_lt (h.limit.trans (by decide : 2^62 < B))

theorem valid (v : Input) (L : PtxHeapLayout 1 1) :
    (v.cycle L).Valid v.call code := by
  rw [Input.cycle]
  split
  · exact ⟨rfl,rfl,.inr rfl,fun _ => kept% 16⟩
  · exact ⟨rfl,rfl,.inl rfl,fun _ => kept% 16⟩

theorem boot (h : Valid v) (d : Device v.call P L code) (r : Accesses P.init P.init R) :
    Through P t R W P.init (v.call.start t) P.init ((v.cycle L).head v.call (v.call.index t)) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have p0 := r.get (d.io t).params
  have p1 := r.get (d.io t).inputs
  have p2 := r.get (d.io t).outputs
  have cols := u.header (j:=1) args rfl h.shape.small.2.1
  have degree := u.header (j:=2) args rfl h.shape.small.2.2.1
  have il := u.header (j:=7) args rfl (inverse_lt v.s.limbs)
  have limbs := u.header (j:=3) args rfl h.shape.small.2.2.2.1
  have word := u.header (j:=4) args rfl h.shape.width_lt
  have rr := h.rows.trans_lt h.shape.small.1
  have cc := h.cols.trans_lt h.shape.small.2.1
  have ll := h.coeffs.trans_lt h.shape.small.2.2.1
  have row := u.fixed (j:=0) args rfl ((Nat.le_add_right ..).trans_lt rr)
  have col := u.fixed (j:=1) args rfl ((Nat.le_add_right ..).trans_lt cc)
  have height := u.fixed (j:=2) args rfl ((Nat.le_add_left ..).trans_lt rr)
  have width := u.fixed (j:=3) args rfl ((Nat.le_add_left ..).trans_lt cc)
  have start := u.fixed (j:=4) args rfl ((Nat.le_add_right ..).trans_lt ll)
  have len := u.fixed (j:=5) args rfl ((Nat.le_add_left ..).trans_lt ll)
  have iw := u.fixed (j:=6) args rfl (inverse_lt v.w)
  have ilen := u.fixed (j:=7) args rfl (inverse_lt v.len)
  have cmp := Regs.guard t (size_eq h) h.limit
  have w := isFour h.shape.width_lt
  have ix := congrArg some (Regs.index t)
  have count := congrArg some (size_eq h)
  have stride := congrArg some (Regs.step v.call)
  let reads : List Scalar.Access :=
    [.load L.paramsAddr,.load L.inViewsDescAddr,.load L.outViewsDescAddr,.load v.s.cols,
     .load v.s.degree,.load (inverse v.s.limbs),.load v.s.limbs,.load v.row,.load v.col,
     .load v.start,.load (inverse v.w),.load (inverse v.len),.load v.h,.load v.w,.load v.len]
  rw [Cycle.head]
  split
  · rename_i active
    have enter := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr active)))
    rw [Input.cycle]
    split
    · rename_i hw
      refine through (path:=.block 29 reads (.branch false (.block 7 [.load v.s.width]
        (.branch true .stop)))) (d.code t) ?_
      exact path%[p0,p1,p2,1,cols,degree,il,limbs,2,row,col,start,iw,ilen,7,height,1,width,1,len,2,
        enter,word,6,congrArg some (w.trans (decide_eq_true hw)),rfl,rfl,ix,count,stride,kept% 13]
    · rename_i hw
      refine through (path:=.block 29 reads (.branch false (.block 7 [.load v.s.width]
        (.branch false (.branch true .stop))))) (d.code t) ?_
      exact path%[p0,p1,p2,1,cols,degree,il,limbs,2,row,col,start,iw,ilen,7,height,1,width,1,len,2,
        enter,word,6,congrArg some (w.trans (decide_eq_false hw)),rfl,rfl,rfl,ix,count,stride,
        kept% 13]
  · rename_i idle
    have leave := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    rw [show (v.cycle L).last = 140 by unfold Input.cycle;split <;> rfl]
    refine through (path:=.block 29 reads (.branch true .stop)) (d.code t) ?_
    exact path%[p0,p1,p2,1,cols,degree,il,limbs,2,row,col,start,iw,ilen,7,height,1,width,1,len,2,
      leave,rfl,rfl,True.intro]

def raw (v : Input) (i : ℕ) :=
  let u := divWord i v.len (inverse v.len)
  let poly := divWord u v.s.limbs (inverse v.s.limbs)
  let row := Coord.translatedQuot poly v.w v.row
  let col := Coord.translatedRem poly v.w v.col
  let lin := plus col (low row v.s.cols)
  let slot := plus (low lin v.s.limbs) (modWord u v.s.limbs (inverse v.s.limbs))
  plus (plus (modWord i v.len (inverse v.len)) v.start) (low slot v.s.degree)

theorem raw_eq (h : Valid v) (hi : i < v.size) : raw v i = v.src i := by
  have a := hi.trans (h.limit.trans (by decide : 2^62 < B))
  have b := Coord.top a v.len
  have c := Coord.top b v.s.limbs
  have w := (Nat.le_add_left ..).trans_lt (h.cols.trans_lt h.shape.small.2.1)
  have l := (Nat.le_add_left ..).trans_lt (h.coeffs.trans_lt h.shape.small.2.2.1)
  have d := h.shape.small.2.2.2.1
  calc
    raw v i = v.src i % B := by
      simp only [raw,Input.src,div_eq a h.length l,mod_eq a h.length l,
        div_eq b h.shape.limbs d,mod_eq b h.shape.limbs d,
        Coord.translate_div c h.width w,Coord.translate_mod c h.width w,plus_eq,low_eq,
        base,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
      congr 1;ring
    _ = _ := Nat.mod_eq_of_lt ((h.range hi).trans (h.shape.bound.trans (by decide : 2^62 < B)))

theorem body (h : Valid v) (d : Device v.call P L code) (hi : i < v.size)
    (r : Accesses P.init M R) (own : ∀ l, bytes 6 (v.s.width*i) v.s.width l → W l) :
    Through P t R W M ((v.cycle L).body i) (Word.put M 6 (v.s.width*i) v.s.width (v.value i))
      ((v.cycle L).test v.call (plus i v.call.step)) := by
  have u := source (d.io t) r
  let after := Word.put M 6 (v.s.width*i) v.s.width (v.value i)
  have get (j : ℕ) (width : v.s.width = 2^j) (small : j ≤ 3) :=
    move (u.readAt (v:=v.s.matrix v.x) 0 rfl (h.range hi) width small)
      (congrArg (fun k => IntOp.ptr (L.inAddrs 0) k j) (raw_eq h hi))
  rcases h.shape.width with width|width
  · rw [Input.cycle,ite_eq_left width]
    have put := storeAt (d.io t) hi (j:=2) width (.inl rfl) own
      (sp:=.sp .global) (.inr rfl) M (v.value i)
    refine through (path:=.block 49 [.load (L.inAddrs 0),.load (L.outAddrs 0),
      .load (v.value i),.store after] .stop) (d.code t) ?_
    exact path%[37,u.input 0,1,u.output,3,get 2 width (by decide),2,put,2,rfl,rfl,kept% 17]
  · rw [Input.cycle,ite_eq_right (by omega)]
    have put := storeAt (d.io t) hi (j:=3) width (.inr rfl) own
      (sp:=.sp .global) (.inr rfl) M (v.value i)
    refine through (path:=.block 49 [.load (L.inAddrs 0),.load (L.outAddrs 0),
      .load (v.value i),.store after] .stop) (d.code t) ?_
    exact path%[37,u.input 0,1,u.output,3,get 3 width (by decide),2,put,2,rfl,rfl,kept% 17]

theorem correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    v.call.Correct sliceArt v.value := by
  refine Invocation.certify (ntt:=false) slice_ptx_decoded
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ rfl h.pos fits ?_
  intro P L d
  exact Cycle.linear d rfl (valid v L) h.pos h.limit rfl (fun _ _ => rfl)
    (fun _ _ _ => boot h d) (fun _ _ hi _ _ _ => body h d hi)

end SigabaNeo.Lattices.GPU.Runtime.Slice
