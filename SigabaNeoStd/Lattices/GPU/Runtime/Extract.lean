import SigabaNeoStd.Lattices.GPU.Runtime.Cycle
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeExtractCoefficient

namespace SigabaNeo.Lattices.GPU.Runtime.Extract
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

/-! Extract a vector of coefficients from every polynomial and CRT limb.
Indices are input words, including repeated and out-of-range positions. -/
open Regs Reduction DoubleWord
local notation "B" => (2^64 : ℕ)
abbrev code := extractCoefficient_kernel.body

structure Input where
  s : Shape
  n : ℕ
  index : ℕ → ℕ
  x : ℕ → ℕ

namespace Input
def size (v : Input) := v.s.polys * v.s.limbs * v.n
def indices (v : Input) : Buffer := ⟨8,v.n,v.index⟩
def k (v : Input) (i : ℕ) := v.indices.get (i%v.n)
def src (v : Input) (i : ℕ) := i/v.n*v.s.degree + v.k i
def value (v : Input) (i : ℕ) :=
  if v.k i < v.s.degree then v.s.atWord v.x (v.src i) else 0

def call (v : Input) : Invocation 2 :=
  ⟨v.size,v.s.params [v.n,inverse v.n],![v.indices,v.s.matrix v.x],
   v.s.width,v.size,.empty,0⟩

def regs (v : Input) (L : PtxHeapLayout 2 1) (i : ℕ) : Bindings :=
  [(19,i),(25,v.size),(31,v.call.step),(32,L.inViewsDescAddr),(33,L.outViewsDescAddr),
   (12,inverse v.n),(24,v.n),(8,v.s.degree)]

def cycle (v : Input) (L : PtxHeapLayout 2 1) : Cycle :=
  if v.s.width = 4 then ⟨33,98,64,60,v.regs L⟩ else ⟨66,98,97,87,v.regs L⟩

end Input

variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 2 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i : ℕ}

structure Valid (v : Input) : Prop where
  shape : v.s.Valid
  count : 0 < v.n
  limit : v.size < 2^62

theorem Valid.pos (h : Valid v) : 0 < v.size :=
  Nat.mul_pos (Nat.mul_pos h.shape.polys h.shape.limbs) h.count

theorem Valid.small (h : Valid v) : v.n < B :=
  (Nat.le_mul_of_pos_left _ (Nat.mul_pos h.shape.polys h.shape.limbs)).trans_lt
    (lt_trans h.limit (by decide))

theorem Valid.range (h : Valid v) (hi : i < v.size) (hk : v.k i < v.s.degree) :
    v.src i < v.s.count := by
  have top := (Nat.div_lt_iff_lt_mul h.count).mpr hi
  have b := Nat.mul_le_mul_right v.s.degree top
  rw [Nat.succ_mul] at b
  rw [Input.src,Shape.count,Shape.stride,Nat.mul_comm v.s.degree,← Nat.mul_assoc]
  exact (Nat.add_lt_add_left hk _).trans_le b

theorem size_eq (h : Valid v) :
    low (low (low v.s.cols v.s.rows) v.s.limbs) v.n = v.call.work := by
  simp only [low_eq,Nat.mod_mul_mod]
  rw [Nat.mul_comm v.s.cols]
  exact Nat.mod_eq_of_lt (h.limit.trans (by decide : 2^62 < B))

theorem valid (v : Input) (L : PtxHeapLayout 2 1) :
    (v.cycle L).Valid v.call code := by
  rw [Input.cycle]
  split
  · exact ⟨rfl,rfl,.inr rfl,fun _ => kept% 8⟩
  · exact ⟨rfl,rfl,.inl rfl,fun _ => kept% 8⟩

theorem boot (h : Valid v) (d : Device v.call P L code) (r : Accesses P.init P.init R) :
    Through P t R W P.init (v.call.start t) P.init ((v.cycle L).head v.call (v.call.index t)) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params [v.n,inverse v.n] := rfl
  have p0 := r.get (d.io t).params
  have p1 := r.get (d.io t).inputs
  have p2 := r.get (d.io t).outputs
  have rows := u.header (j:=0) args rfl h.shape.small.1
  have cols := u.header (j:=1) args rfl h.shape.small.2.1
  have degree := u.header (j:=2) args rfl h.shape.small.2.2.1
  have limbs := u.header (j:=3) args rfl h.shape.small.2.2.2.1
  have width := u.header (j:=4) args rfl h.shape.width_lt
  have n := u.fixed (j:=0) args rfl h.small
  have inv := u.fixed (j:=1) args rfl (inverse_lt v.n)
  have cmp := Regs.guard t (size_eq h) h.limit
  have w := isFour h.shape.width_lt
  have ix := congrArg some (Regs.index t)
  have count := congrArg some (size_eq h)
  have stride := congrArg some (Regs.step v.call)
  let reads : List Scalar.Access :=
    [.load L.paramsAddr,.load L.inViewsDescAddr,.load L.outViewsDescAddr,.load v.s.degree,
     .load v.s.limbs,.load (inverse v.n),.load v.s.cols,.load v.s.rows,.load v.n]
  rw [Cycle.head]
  split
  · rename_i active
    have enter := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr active)))
    rw [Input.cycle]
    split
    · rename_i hw
      refine through (path:=.block 23 reads (.branch false
        (.block 7 [.load v.s.width] (.branch true .stop)))) (d.code t) ?_
      exact path%[p0,p1,p2,1,degree,limbs,2,inv,7,cols,rows,2,n,2,enter,
        width,6,congrArg some (w.trans (decide_eq_true hw)),rfl,rfl,ix,count,stride,kept% 5]
    · rename_i hw
      refine through (path:=.block 23 reads (.branch false
        (.block 7 [.load v.s.width] (.branch false (.branch true .stop))))) (d.code t) ?_
      exact path%[p0,p1,p2,1,degree,limbs,2,inv,7,cols,rows,2,n,2,enter,
        width,6,congrArg some (w.trans (decide_eq_false hw)),rfl,rfl,rfl,ix,count,stride,kept% 5]
  · rename_i idle
    have leave := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    rw [show (v.cycle L).last = 98 by unfold Input.cycle;split <;> rfl]
    refine through (path:=.block 23 reads (.branch true .stop)) (d.code t) ?_
    exact path%[p0,p1,p2,1,degree,limbs,2,inv,7,cols,rows,2,n,2,leave,rfl,rfl,True.intro]

def raw (v : Input) (i : ℕ) :=
  plus (low (divWord i v.n (inverse v.n)) v.s.degree) (v.k i)

theorem get {e : Env Reg Loc} (h : Valid v) (hi : i < v.size) (hk : v.k i < v.s.degree)
    (u : Source v.call L e M R) {j : ℕ} (w : v.s.width = 2^j) (small : j ≤ 3) :
    Load e R M (.sp .global) (2^j) (IntOp.ptr (L.inAddrs 1) (raw v i) j)
      (v.s.atWord v.x (v.src i)) := by
  have b := h.range hi hk
  have eq : raw v i = v.src i := by
    rw [raw,div_eq (hi.trans (h.limit.trans (by decide : 2^62 < B))) h.count h.small,
      plus_eq,low_eq,Nat.mod_add_mod]
    exact Nat.mod_eq_of_lt (b.trans (h.shape.bound.trans (by decide : 2^62 < B)))
  rw [eq]
  exact u.readAt (v:=v.s.matrix v.x) _ rfl b w small

theorem body (h : Valid v) (d : Device v.call P L code) (hi : i < v.size)
    (r : Accesses P.init M R) (own : ∀ l, bytes 6 (v.s.width*i) v.s.width l → W l) :
    Through P t R W M ((v.cycle L).body i) (Word.put M 6 (v.s.width*i) v.s.width (v.value i))
      ((v.cycle L).test v.call (plus i v.call.step)) := by
  have u := source (d.io t) r
  have rem := mod_eq (hi.trans (h.limit.trans (by decide : 2^62 < B))) h.count h.small
  have which := u.readAt (v:=v.indices) 0 rfl (Nat.mod_lt i h.count) (j:=3) rfl (by decide)
  have ix := move which (congrArg (fun k => IntOp.ptr (L.inAddrs 0) k 3) rem)
  have cmp := IntOp.ge (show v.k i < B from v.indices.fits _) h.shape.small.2.2.1
  let reads : List Scalar.Access :=
    [.load (L.inAddrs 0),.load (L.outAddrs 0),.load (v.k i)]
  let after := Word.put M 6 (v.s.width*i) v.s.width (v.value i)
  have store (j : ℕ) (w : v.s.width = 2^j) (small : j = 2 ∨ j = 3) :=
    storeAt (d.io t) hi w small own (sp:=.sp .global) (.inr rfl) M (v.value i)
  rcases h.shape.width with width|width
  · rw [Input.cycle,ite_eq_left width]
    have put := store 2 width (.inl rfl)
    by_cases hk : v.k i < v.s.degree
    · have take := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr hk)))
      have read := get h hi hk u (j:=2) width (by decide)
      have eq : v.value i = v.s.atWord v.x (v.src i) := ite_eq_left hk
      have read' := Regs.equals read eq.symm
      refine through (path:=.block 14 reads (.branch false (.block 10
        [.load (L.inAddrs 1),.load (v.value i)] (.block 6 [.store after] .stop)))) (d.code t) ?_
      exact path%[6,u.input 0,3,u.output,ix,2,take,5,u.input 1,3,read',3,put,2,rfl,rfl,kept% 9]
    · have skip := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt hk)))
      refine through (path:=.block 14 reads (.branch true (.block 6 [.store after] .stop)))
        (d.code t) ?_
      have eq : v.value i = 0 := ite_eq_right hk
      rw [eq] at put
      unfold after
      rw [eq]
      exact path%[6,u.input 0,3,u.output,ix,2,skip,3,put,2,rfl,rfl,kept% 9]
  · rw [Input.cycle,ite_eq_right (by omega)]
    have put := store 3 width (.inr rfl)
    by_cases hk : v.k i < v.s.degree
    · have take := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr hk)))
      have read := get h hi hk u (j:=3) width (by decide)
      have eq : v.value i = v.s.atWord v.x (v.src i) := ite_eq_left hk
      have read' := Regs.equals read eq.symm
      refine through (path:=.block 14 reads (.branch false (.block 10
        [.load (L.inAddrs 1),.load (v.value i)] (.block 6 [.store after] .stop)))) (d.code t) ?_
      exact path%[7,u.input 0,3,u.output,ix,1,take,5,u.input 1,3,read',3,put,2,rfl,rfl,kept% 9]
    · have skip := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt hk)))
      refine through (path:=.block 14 reads (.branch true (.block 6 [.store after] .stop)))
        (d.code t) ?_
      have eq : v.value i = 0 := ite_eq_right hk
      rw [eq] at put
      unfold after
      rw [eq]
      exact path%[7,u.input 0,3,u.output,ix,1,skip,3,put,2,rfl,rfl,kept% 9]

theorem correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    v.call.Correct extractCoefficientArt v.value := by
  refine Invocation.certify (ntt:=false) extractCoefficient_ptx_decoded
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ rfl h.pos fits ?_
  intro P L d
  exact Cycle.linear d rfl (valid v L) h.pos h.limit rfl (fun _ _ => rfl)
    (fun _ _ _ => boot h d) (fun _ _ hi _ _ _ => body h d hi)

end SigabaNeo.Lattices.GPU.Runtime.Extract
