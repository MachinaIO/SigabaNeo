import SigabaNeoStd.Lattices.GPU.Runtime.Coordinates
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeConcat

namespace SigabaNeo.Lattices.GPU.Runtime.Concat
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6800000

open Regs Reduction DoubleWord
local notation "B" => (2^64 : ℕ)
abbrev code := concat_kernel.body

/-! Concatenate on either axis or place two blocks on the diagonal (axis 2).
The complement of those two rectangles is zero-filled. -/

structure Input where
  s : Shape
  h : ℕ
  w : ℕ
  axis : ℕ
  x : ℕ → ℕ
  y : ℕ → ℕ

namespace Input
def rows (v : Input) := (if v.axis = 1 then 0 else v.h)+v.s.rows
def cols (v : Input) := (if v.axis = 0 then 0 else v.w)+v.s.cols
def args (v : Input) := [v.h,v.w,v.axis,inverse v.cols]
def size (v : Input) := v.rows*v.cols*v.s.stride
def second (v : Input) : Buffer := ⟨v.s.width,v.h*v.w*v.s.stride,v.y⟩
def row (v : Input) (i : ℕ) := i/v.s.stride/v.cols
def col (v : Input) (i : ℕ) := i/v.s.stride%v.cols
def src (v : Input) (i : ℕ) := (v.row i*v.s.cols+v.col i)*v.s.stride+i%v.s.stride
def src' (v : Input) (i : ℕ) :=
  ((v.row i-(v.rows-v.h))*v.w+(v.col i-(v.cols-v.w)))*v.s.stride+i%v.s.stride
def value (v : Input) (i : ℕ) :=
  if v.row i < v.s.rows ∧ v.col i < v.s.cols then v.s.atWord v.x (v.src i)
  else if v.row i < v.rows-v.h ∨ v.col i < v.cols-v.w then 0
  else v.second.get (v.src' i)

def call (v : Input) : Invocation 2 :=
  ⟨v.size,v.s.params v.args,![v.s.matrix v.x,v.second],v.s.width,v.size,.empty,0⟩

def regs (v : Input) (L : PtxHeapLayout 2 1) (i : ℕ) : Bindings :=
  [(32,i),(34,v.size),(42,v.call.step),(25,v.rows),(19,v.cols),(10,v.s.stride),
   (38,minus v.rows v.h),(39,minus v.cols v.w),(43,minus v.h v.rows),(44,minus v.w v.cols),
   (45,L.inViewsDescAddr),(46,L.outViewsDescAddr),(11,inverse v.s.stride),(20,inverse v.cols),
   (24,v.s.rows),(18,v.s.cols),(16,v.w)]

def cycle (v : Input) (L : PtxHeapLayout 2 1) : Cycle :=
  if v.s.width = 4 then ⟨46,161,102,94,v.regs L⟩ else ⟨104,161,160,142,v.regs L⟩

end Input

variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 2 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i : ℕ}

structure Valid (v : Input) : Prop where
  shape : v.s.Valid
  height : 0 < v.h
  width : 0 < v.w
  axis_lt : v.axis ≤ 2
  columns : v.axis = 0 → v.w = v.s.cols
  rows : v.axis = 1 → v.h = v.s.rows
  limit : v.size < 2^62

namespace Valid

theorem axis (h : Valid v) : v.axis < B := h.axis_lt.trans_lt (by decide)
theorem rp (h : Valid v) : 0 < v.rows := h.shape.rows.trans_le (Nat.le_add_left ..)
theorem cp (h : Valid v) : 0 < v.cols := h.shape.cols.trans_le (Nat.le_add_left ..)
theorem pos (h : Valid v) : 0 < v.size := Nat.mul_pos (Nat.mul_pos h.rp h.cp) h.shape.stride
theorem bottom (h : Valid v) : v.h ≤ v.rows := by
  unfold Input.rows
  split
  · rename_i e; rw [h.rows e,zero_add]
  · exact Nat.le_add_right ..
theorem right (h : Valid v) : v.w ≤ v.cols := by
  unfold Input.cols
  split
  · rename_i e; rw [h.columns e,zero_add]
  · exact Nat.le_add_right ..
theorem cells (h : Valid v) : v.rows*v.cols < B :=
  (Nat.le_mul_of_pos_right _ h.shape.stride).trans_lt (h.limit.trans (by decide : 2^62 < B))
theorem rb (h : Valid v) : v.rows < B := (Nat.le_mul_of_pos_right _ h.cp).trans_lt h.cells
theorem cb (h : Valid v) : v.cols < B := (Nat.le_mul_of_pos_left _ h.rp).trans_lt h.cells
theorem row (h : Valid v) (hi : i < v.size) : v.row i < v.rows :=
  Coord.unpack (Coord.unpack hi h.shape.stride) h.cp
theorem col (h : Valid v) (i : ℕ) : v.col i < v.cols := Nat.mod_lt _ h.cp

end Valid

def total (axis k size n : ℕ) :=
  plus (IntOp.choose 0 size (AluOp.apply (.setp .eq 64 true) [axis,k])) n

theorem rows_eq (h : Valid v) : total v.axis 1 v.h v.s.rows = v.rows := by
  rw [total,eq64 h.axis (by decide),IntOp.choose_eq,plus_eq]
  simp only [decide_eq_true_eq]
  exact Nat.mod_eq_of_lt h.rb

theorem cols_eq (h : Valid v) : total v.axis 0 v.w v.s.cols = v.cols := by
  rw [total,eq64 h.axis (by decide),IntOp.choose_eq,plus_eq]
  simp only [decide_eq_true_eq]
  exact Nat.mod_eq_of_lt h.cb

theorem stride_eq (h : Valid v) : low v.s.degree v.s.limbs = v.s.stride :=
  (low_eq ..).trans (Nat.mod_eq_of_lt h.shape.small.2.2.2.2.1)

theorem size_eq (h : Valid v) :
    low (low (total v.axis 0 v.w v.s.cols) (low v.s.degree v.s.limbs))
      (total v.axis 1 v.h v.s.rows) = v.call.work := by
  rw [rows_eq h,cols_eq h,stride_eq h,low_eq,low_eq,Nat.mod_mul_mod,Nat.mul_comm _ v.rows,
    ← Nat.mul_assoc]
  exact Nat.mod_eq_of_lt (h.limit.trans (by decide : 2^62 < B))

theorem valid (v : Input) (L : PtxHeapLayout 2 1) :
    (v.cycle L).Valid v.call code := by
  rw [Input.cycle]
  split
  · exact ⟨rfl,rfl,.inr rfl,fun _ => kept% 17⟩
  · exact ⟨rfl,rfl,.inl rfl,fun _ => kept% 17⟩

theorem boot (h : Valid v) (d : Device v.call P L code) (r : Accesses P.init P.init R) :
    Through P t R W P.init (v.call.start t) P.init ((v.cycle L).head v.call (v.call.index t)) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have p0 := r.get (d.io t).params
  have p1 := r.get (d.io t).inputs
  have p2 := r.get (d.io t).outputs
  have degree := u.header (j:=2) args rfl h.shape.small.2.2.1
  have limbs := u.header (j:=3) args rfl h.shape.small.2.2.2.1
  have isx := u.header (j:=8) args rfl (inverse_lt v.s.stride)
  have cols := u.header (j:=1) args rfl h.shape.small.2.1
  have rows := u.header (j:=0) args rfl h.shape.small.1
  have word := u.header (j:=4) args rfl h.shape.width_lt
  have axis := u.fixed (j:=2) args rfl h.axis
  have height := u.fixed (j:=0) args rfl (h.bottom.trans_lt h.rb)
  have width := u.fixed (j:=1) args rfl (h.right.trans_lt h.cb)
  have inv := u.fixed (j:=3) args rfl (inverse_lt v.cols)
  have n := congrArg some (rows_eq h)
  have m := congrArg some (cols_eq h)
  have s := congrArg some (stride_eq h)
  have top := congrArg some (show minus (total v.axis 1 v.h v.s.rows) v.h =
      minus v.rows v.h by rw [rows_eq h])
  have left := congrArg some (show minus (total v.axis 0 v.w v.s.cols) v.w =
      minus v.cols v.w by rw [cols_eq h])
  have nr := congrArg some (show minus v.h (total v.axis 1 v.h v.s.rows) =
      minus v.h v.rows by rw [rows_eq h])
  have nc := congrArg some (show minus v.w (total v.axis 0 v.w v.s.cols) =
      minus v.w v.cols by rw [cols_eq h])
  have cmp := Regs.guard t (size_eq h) h.limit
  have w := isFour h.shape.width_lt
  have ix := congrArg some (Regs.index t)
  have count := congrArg some (size_eq h)
  have stride := congrArg some (Regs.step v.call)
  let reads : List Scalar.Access :=
    [.load L.paramsAddr,.load L.inViewsDescAddr,.load L.outViewsDescAddr,.load v.s.degree,
     .load v.s.limbs,.load (inverse v.s.stride),.load v.axis,.load v.w,.load v.s.cols,
     .load (inverse v.cols),.load v.h,.load v.s.rows]
  rw [Cycle.head]
  split
  · rename_i active
    have enter := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr active)))
    rw [Input.cycle]
    split
    · rename_i hw
      refine through (path:=.block 32 reads (.branch false (.block 11 [.load v.s.width]
        (.branch true .stop)))) (d.code t) ?_
      exact path%[p0,p1,p2,1,degree,limbs,1,isx,2,axis,1,width,1,cols,1,inv,1,height,1,rows,11,
        enter,word,10,congrArg some (w.trans (decide_eq_true hw)),rfl,rfl,ix,count,stride,n,m,s,
        top,left,nr,nc,kept% 7]
    · rename_i hw
      refine through (path:=.block 32 reads (.branch false (.block 11 [.load v.s.width]
        (.branch false (.branch true .stop))))) (d.code t) ?_
      exact path%[p0,p1,p2,1,degree,limbs,1,isx,2,axis,1,width,1,cols,1,inv,1,height,1,rows,11,
        enter,word,10,congrArg some (w.trans (decide_eq_false hw)),rfl,rfl,rfl,ix,count,stride,n,m,
        s,top,left,nr,nc,kept% 7]
  · rename_i idle
    have leave := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    rw [show (v.cycle L).last = 161 by unfold Input.cycle;split <;> rfl]
    refine through (path:=.block 32 reads (.branch true .stop)) (d.code t) ?_
    exact path%[p0,p1,p2,1,degree,limbs,1,isx,2,axis,1,width,1,cols,1,inv,1,height,1,rows,11,leave,
      rfl,rfl,True.intro]

private theorem difference {x y : ℕ} (le : y ≤ x) (hx : x < B) : minus x y = x-y := by
  rw [minus_eq _ _ (by unfold base;omega)]
  unfold base;omega

private theorem translate {x y z : ℕ} (le : y ≤ x) (hx : x < B)
    (hz : z < x) (lo : x-y ≤ z) : plus (minus y x) z = z-(x-y) := by
  rw [plus_eq,minus_eq _ _ (by unfold base;omega),Nat.mod_add_mod]
  unfold base;omega

def within (v : Input) (i : ℕ) :=
  IntOp.both (IntOp.ltU 64 (v.row i) v.s.rows) (IntOp.ltU 64 (v.col i) v.s.cols)
def gap (v : Input) (i : ℕ) :=
  IntOp.either (IntOp.ltU 64 (v.row i) (minus v.rows v.h))
    (IntOp.ltU 64 (v.col i) (minus v.cols v.w))

theorem choices (h : Valid v) (hi : i < v.size) :
    IntOp.taken (within v i) = decide (v.row i < v.s.rows ∧ v.col i < v.s.cols) ∧
    IntOp.taken (gap v i) = decide (v.row i < v.rows-v.h ∨ v.col i < v.cols-v.w) := by
  have r := (h.row hi).trans h.rb
  have c := (h.col i).trans h.cb
  constructor
  · rw [within,IntOp.ltU_eq r h.shape.small.1,IntOp.ltU_eq c h.shape.small.2.1,
      IntOp.both_eq,IntOp.taken_bit]
    simp
  · rw [gap,difference h.bottom h.rb,difference h.right h.cb,
      IntOp.ltU_eq r ((Nat.sub_le ..).trans_lt h.rb),
      IntOp.ltU_eq c ((Nat.sub_le ..).trans_lt h.cb),IntOp.either_eq,IntOp.taken_bit]
    simp

def addr (v : Input) (i : ℕ) :=
  plus (low (plus (low (v.row i) v.s.cols) (v.col i)) v.s.stride) (i%v.s.stride)
def addr' (v : Input) (i : ℕ) :=
  let r := plus (minus v.h v.rows) (v.row i)
  let c := plus (minus v.w v.cols) (v.col i)
  plus (low (plus c (low r v.w)) v.s.stride) (i%v.s.stride)

theorem first (h : Valid v) (i : ℕ) (inside : v.row i < v.s.rows ∧ v.col i < v.s.cols) :
    v.src i < v.s.count ∧ addr v i = v.src i := by
  have b : v.src i < v.s.count :=
    Coord.pack (Coord.pack inside.1 inside.2) (Nat.mod_lt _ h.shape.stride)
  refine ⟨b,?_⟩
  simp only [addr,plus_eq,low_eq,base,Nat.mod_mul_mod,Nat.mod_add_mod]
  exact Nat.mod_eq_of_lt (b.trans (h.shape.bound.trans (by decide : 2^62 < B)))

theorem second (h : Valid v) (hi : i < v.size)
    (inside : ¬(v.row i < v.rows-v.h ∨ v.col i < v.cols-v.w)) :
    v.src' i < v.second.count ∧ addr' v i = v.src' i := by
  have r := h.row hi
  have c := h.col i
  have y := h.bottom
  have x := h.right
  have b : v.src' i < v.h*v.w*v.s.stride :=
    Coord.pack (Coord.pack (show v.row i-(v.rows-v.h) < v.h by omega)
      (show v.col i-(v.cols-v.w) < v.w by omega)) (Nat.mod_lt _ h.shape.stride)
  refine ⟨b,?_⟩
  simp only [addr',translate y h.rb r (by omega),translate x h.cb c (by omega),
    Coord.plus_low]
  simp only [plus_eq,low_eq,base,Nat.mod_mul_mod,Nat.mod_add_mod]
  apply Nat.mod_eq_of_lt
  exact (b.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul y x))).trans
    (h.limit.trans (by decide : 2^62 < B))

def select (v : Input) (L : PtxHeapLayout 2 1) (i : ℕ) (j : ℕ) :=
  if j = 2 then point 64 ([(58,v.row i),(61,v.col i),(64,i%v.s.stride)] ++ v.regs L i)
  else point 122 ([(106,v.row i),(109,v.col i),(112,i%v.s.stride)] ++ v.regs L i)

theorem coords (h : Valid v) (d : Device v.call P L code) (hi : i < v.size)
    (j : ℕ) (wj : v.s.width = 2^j) (small : j = 2 ∨ j = 3) :
    Through P t R W M ((v.cycle L).body i) M (select v L i j) := by
  have b := hi.trans (h.limit.trans (by decide : 2^62 < B))
  have lim := h.shape.small.2.2.2.2.1
  have n := div_eq b h.shape.stride lim
  have m := mod_eq b h.shape.stride lim
  have r : divWord (divWord i v.s.stride (inverse v.s.stride)) v.cols (inverse v.cols) =
      v.row i := by rw [n,div_eq (Coord.top b _) h.cp h.cb];rfl
  have c : modWord (divWord i v.s.stride (inverse v.s.stride)) v.cols (inverse v.cols) =
      v.col i := by rw [n,mod_eq (Coord.top b _) h.cp h.cb];rfl
  rcases small with rfl|rfl
  · rw [Input.cycle,ite_eq_left (show v.s.width = 4 from wj)]
    refine through (path:=.block 18 [] .stop) (d.code t) ?_
    exact path%[18,rfl,rfl,congrArg some r,congrArg some c,congrArg some m,kept% 17]
  · rw [Input.cycle,ite_eq_right (show v.s.width ≠ 4 by omega)]
    refine through (path:=.block 18 [] .stop) (d.code t) ?_
    exact path%[18,rfl,rfl,congrArg some r,congrArg some c,congrArg some m,kept% 17]

theorem body (h : Valid v) (d : Device v.call P L code) (hi : i < v.size)
    (r : Accesses P.init M R) (own : ∀ l, bytes 6 (v.s.width*i) v.s.width l → W l) :
    Through P t R W M ((v.cycle L).body i) (Word.put M 6 (v.s.width*i) v.s.width (v.value i))
      ((v.cycle L).test v.call (plus i v.call.step)) := by
  have u := source (d.io t) r
  let after := Word.put M 6 (v.s.width*i) v.s.width (v.value i)
  have q := choices h hi
  have get (j : ℕ) (w : v.s.width = 2^j) (b : j ≤ 3) (yes : v.row i < v.s.rows ∧ v.col i < v.s.cols) :
      Load (P.env t) R M (.sp .global) (2^j) (IntOp.ptr (L.inAddrs 0) (addr v i) j)
        (v.value i) := by
    rw [(first h i yes).2,Input.value,ite_eq_left yes]
    exact u.readAt (v:=v.s.matrix v.x) 0 rfl (first h i yes).1 w b
  have get' (j : ℕ) (w : v.s.width = 2^j) (b : j ≤ 3)
      (no : ¬(v.row i < v.s.rows ∧ v.col i < v.s.cols))
      (yes : ¬(v.row i < v.rows-v.h ∨ v.col i < v.cols-v.w)) :
      Load (P.env t) R M (.sp .global) (2^j) (IntOp.ptr (L.inAddrs 1) (addr' v i) j)
        (v.value i) := by
    rw [(second h hi yes).2,Input.value,ite_eq_right no,ite_eq_right yes]
    exact u.readAt (v:=v.second) 1 rfl (second h hi yes).1 w b
  rcases h.shape.width with w|w
  · refine (coords h d hi 2 w (.inl rfl)).chain ?_
    rw [Input.cycle,ite_eq_left w]
    have put := storeAt (d.io t) hi (j:=2) w (.inl rfl) own
      (sp:=.sp .global) (.inr rfl) M (v.value i)
    by_cases a : v.row i < v.s.rows ∧ v.col i < v.s.cols
    · have take := congrArg some (q.1.trans (decide_eq_true a))
      have read := get 2 w (by decide) a
      refine through (path:=.block 3 [] (.branch true
        (.block 9 [.load (L.inAddrs 0),.load (v.value i)] (.branch true
        (.block 7 [.load (L.outAddrs 0),.store after] .stop))))) (d.code t) ?_
      exact path%[3,take,4,u.input 0,3,read,rfl,u.output,3,put,2,rfl,rfl,kept% 18]
    · have take := congrArg some (q.1.trans (decide_eq_false a))
      by_cases b : v.row i < v.rows-v.h ∨ v.col i < v.cols-v.w
      · have pad := congrArg some (q.2.trans (decide_eq_true b))
        have eq : v.value i = 0 := by rw [Input.value,ite_eq_right a,ite_eq_left b]
        rw [eq] at put
        refine through (path:=.block 3 [] (.branch false (.branch true (.block 4 [] (.branch true
          (.block 7 [.load (L.outAddrs 0),.store after] .stop)))))) (d.code t) ?_
        unfold after
        rw [eq]
        exact path%[3,take,rfl,4,pad,u.output,3,put,2,rfl,rfl,kept% 18]
      · have pad := congrArg some (q.2.trans (decide_eq_false b))
        have read := get' 2 w (by decide) a b
        refine through (path:=.block 3 [] (.branch false (.branch true (.block 4 [] (.branch false
          (.block 18 [.load (L.inAddrs 1),.load (v.value i),.load (L.outAddrs 0),.store after]
          .stop)))))) (d.code t) ?_
        exact path%[3,take,rfl,4,pad,6,u.input 1,3,read,u.output,3,put,2,rfl,rfl,kept% 18]
  · refine (coords h d hi 3 w (.inr rfl)).chain ?_
    rw [Input.cycle,ite_eq_right (by omega)]
    have put := storeAt (d.io t) hi (j:=3) w (.inr rfl) own
      (sp:=.sp .global) (.inr rfl) M (v.value i)
    by_cases a : v.row i < v.s.rows ∧ v.col i < v.s.cols
    · have take := congrArg some (q.1.trans (decide_eq_true a))
      have read := get 3 w (by decide) a
      refine through (path:=.block 3 [] (.branch true
        (.block 9 [.load (L.inAddrs 0),.load (v.value i)] (.branch true
        (.block 7 [.load (L.outAddrs 0),.store after] .stop))))) (d.code t) ?_
      exact path%[3,take,4,u.input 0,3,read,rfl,u.output,3,put,2,rfl,rfl,kept% 18]
    · have take := congrArg some (q.1.trans (decide_eq_false a))
      by_cases b : v.row i < v.rows-v.h ∨ v.col i < v.cols-v.w
      · have pad := congrArg some (q.2.trans (decide_eq_true b))
        have eq : v.value i = 0 := by rw [Input.value,ite_eq_right a,ite_eq_left b]
        rw [eq] at put
        refine through (path:=.block 3 [] (.branch false (.branch true (.block 4 [] (.branch true
          (.block 7 [.load (L.outAddrs 0),.store after] .stop)))))) (d.code t) ?_
        unfold after
        rw [eq]
        exact path%[3,take,rfl,4,pad,u.output,3,put,2,rfl,rfl,kept% 18]
      · have pad := congrArg some (q.2.trans (decide_eq_false b))
        have read := get' 3 w (by decide) a b
        refine through (path:=.block 3 [] (.branch false (.branch true (.block 4 [] (.branch false
          (.block 18 [.load (L.inAddrs 1),.load (v.value i),.load (L.outAddrs 0),.store after]
          .stop)))))) (d.code t) ?_
        exact path%[3,take,rfl,4,pad,6,u.input 1,3,read,u.output,3,put,2,rfl,rfl,kept% 18]

theorem correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    v.call.Correct concatArt v.value := by
  refine Invocation.certify (ntt:=false) concat_ptx_decoded
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ rfl h.pos fits ?_
  intro P L d
  exact Cycle.linear d rfl (valid v L) h.pos h.limit rfl (fun _ _ => rfl)
    (fun _ _ _ => boot h d) (fun _ _ hi _ _ _ => body h d hi)

end SigabaNeo.Lattices.GPU.Runtime.Concat
