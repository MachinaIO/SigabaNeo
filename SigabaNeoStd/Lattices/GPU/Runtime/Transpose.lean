import SigabaNeoStd.Lattices.GPU.Runtime.Permutation
import SigabaNeoStd.Lattices.GPU.Runtime.BitOps
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeTranspose

namespace SigabaNeo.Lattices.GPU.Runtime.Transpose
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6200000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
abbrev code := transpose_kernel.body

/-! Matrix transpose, coefficient adjoint and evaluation-domain adjoint.
Each lane writes at the permuted address; the inverse permutation
determines which input contributes to each observed output byte. -/

structure Input where
  s : Shape
  adj : Bool
  eval : Bool
  x : ℕ → ℕ

namespace Input
def args (v : Input) := [v.adj.toNat,v.eval.toNat]
def j (v : Input) (i : ℕ) := i%v.s.degree
def twist (v : Input) (i : ℕ) := Coord.twist v.adj v.eval v.s.degree (v.j i)
def dst (v : Input) := Coord.transposed v.s v.adj v.eval
def src (v : Input) := Coord.original v.s v.adj v.eval
def mapped (v : Input) (i : ℕ) :=
  if v.adj ∧ !v.eval ∧ v.j i ≠ 0 then (v.s.q i-v.s.residue v.x i)%v.s.q i
  else v.s.atWord v.x i
def value (v : Input) (i : ℕ) := v.mapped (v.src i)
def call (v : Input) : Invocation 1 :=
  ⟨v.s.count,v.s.params v.args,fun _ => v.s.matrix v.x,v.s.width,v.s.count,.empty,0⟩

def regs (v : Input) (L : PtxHeapLayout 1 1) (i : ℕ) : Bindings :=
  [(21,i),(25,v.s.count),(35,v.call.step),(13,v.s.stride),(30,neg64 v.s.stride),
   (7,L.paramsAddr),(8,inverse v.s.cols),(9,inverse v.s.degree),(10,inverse v.s.limbs),
   (11,v.s.limbs),(12,v.s.degree),(14,inverse v.s.stride),(22,v.s.cols),(23,v.s.rows),
   (29,tailAddr L.paramsAddr v.s.limbs),(36,L.inViewsDescAddr),(37,L.outViewsDescAddr)]

def cycle (v : Input) (L : PtxHeapLayout 1 1) : Cycle :=
  if v.s.width = 4 then ⟨37,206,120,111,v.regs L⟩ else ⟨122,206,205,185,v.regs L⟩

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
  · exact ⟨rfl,rfl,.inr rfl,fun _ => kept% 17⟩
  · exact ⟨rfl,rfl,.inl rfl,fun _ => kept% 17⟩

theorem boot (h : Valid v) (d : Device v.call P L code) (r : Accesses P.init P.init R) :
    Through P t R W P.init (v.call.start t) P.init ((v.cycle L).head v.call (v.call.index t)) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have p0 := r.get (d.io t).params
  have p1 := r.get (d.io t).inputs
  have p2 := r.get (d.io t).outputs
  have ic := u.header (j:=5) args rfl (inverse_lt v.s.cols)
  have idg := u.header (j:=6) args rfl (inverse_lt v.s.degree)
  have il := u.header (j:=7) args rfl (inverse_lt v.s.limbs)
  have limbs := u.header (j:=3) args rfl h.shape.small.2.2.2.1
  have degree := u.header (j:=2) args rfl h.shape.small.2.2.1
  have isx := u.header (j:=8) args rfl (inverse_lt v.s.stride)
  have cols := u.header (j:=1) args rfl h.shape.small.2.1
  have rows := u.header (j:=0) args rfl h.shape.small.1
  have word := u.header (j:=4) args rfl h.shape.width_lt
  have len := congrArg some (Regs.stride h.shape)
  have neg := congrArg some (congrArg neg64 (Regs.stride h.shape))
  have cmp := Regs.guard t (size_eq h) h.limit
  have w := isFour h.shape.width_lt
  have ix := congrArg some (Regs.index t)
  have count := congrArg some (size_eq h)
  have stride := congrArg some (Regs.step v.call)
  let reads : List Scalar.Access :=
    [.load L.paramsAddr,.load L.inViewsDescAddr,.load L.outViewsDescAddr,.load (inverse v.s.cols),
     .load (inverse v.s.degree),.load (inverse v.s.limbs),.load v.s.limbs,.load v.s.degree,
     .load (inverse v.s.stride),.load v.s.cols,.load v.s.rows]
  rw [Cycle.head]
  split
  · rename_i active
    have enter := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr active)))
    rw [Input.cycle]
    split
    · rename_i hw
      refine through (path:=.block 23 reads (.branch false (.block 11 [.load v.s.width]
        (.branch true .stop)))) (d.code t) ?_
      exact path%[p0,p1,p2,1,ic,idg,il,limbs,degree,1,isx,7,cols,rows,3,enter,4,word,6,
        congrArg some (w.trans (decide_eq_true hw)),rfl,rfl,ix,count,stride,len,neg,kept% 12]
    · rename_i hw
      refine through (path:=.block 23 reads (.branch false (.block 11 [.load v.s.width]
        (.branch false (.branch true .stop))))) (d.code t) ?_
      exact path%[p0,p1,p2,1,ic,idg,il,limbs,degree,1,isx,7,cols,rows,3,enter,4,word,6,
        congrArg some (w.trans (decide_eq_false hw)),rfl,rfl,rfl,ix,count,stride,len,neg,kept% 12]
  · rename_i idle
    have leave := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    rw [show (v.cycle L).last = 206 by unfold Input.cycle;split <;> rfl]
    refine through (path:=.block 23 reads (.branch true .stop)) (d.code t) ?_
    exact path%[p0,p1,p2,1,ic,idg,il,limbs,degree,1,isx,7,cols,rows,3,leave,rfl,rfl,True.intro]

def rawJ (v : Input) (i : ℕ) := modWord i v.s.degree (inverse v.s.degree)
def skip (v : Input) (i : ℕ) :=
  IntOp.either (AluOp.apply (.setp .eq 64 true) [rawJ v i,0])
    (AluOp.apply (.setp .eq 64 true) [v.adj.toNat,0])

theorem skipped (h : Valid v) (hj : rawJ v i = v.j i) :
    IntOp.taken (skip v i) = decide (v.j i = 0 ∨ v.adj = false) := by
  have jb := (Nat.mod_lt i h.shape.degree).trans h.shape.small.2.2.1
  rw [skip,hj,eq64 (show v.j i < B from jb) (by decide),eq64 (bool_lt v.adj) (by decide),
    IntOp.either_eq,IntOp.taken_bit]
  cases v.adj <;> simp

theorem flip (h : Valid v) (hi : i < B) (a : v.adj = true) (e : v.eval = true) :
    plus v.s.degree (AluOp.apply (.not 64) [rawJ v i]) = v.twist i := by
  rw [rawJ,mod_eq hi h.shape.degree h.shape.small.2.2.1,
    Coord.reverse_eq (Nat.mod_lt i h.shape.degree) h.shape.small.2.2.1]
  simp [Input.twist,Coord.twist,Input.j,a,e]

theorem negated (h : Valid v) (hi : i < B) (a : v.adj = true) (e : v.eval = false)
    (nz : v.j i ≠ 0) :
    minus v.s.degree (rawJ v i) = v.twist i ∧
    negWord (norm (v.s.atWord v.x i) (v.s.q i)) (v.s.q i%B) = v.mapped i := by
  have q := h.shape.q i
  constructor
  · have b : v.j i < v.s.degree := Nat.mod_lt _ h.shape.degree
    have k := h.shape.small.2.2.1
    have eq : rawJ v i = v.j i := mod_eq hi h.shape.degree k
    rw [eq,minus_eq _ _ (by omega)]
    simp only [Input.twist,Coord.twist,a,e,ite_true,Bool.false_eq_true,ite_false,ite_eq_right nz,
      base]
    omega
  · rw [norm_eq (h.shape.at_lt v.x i) q.1 q.2,neg_eq (Nat.mod_lt _ q.1) q.2]
    simp [Input.mapped,a,e,nz,Shape.residue]

def selected (v : Input) (L : PtxHeapLayout 1 1) (i : ℕ) :=
  if v.s.width = 4 then point 89 ([(43,v.j i),(54,v.twist i),(48,v.mapped i)] ++ v.regs L i)
  else point 174 ([(117,v.j i),(128,v.twist i),(122,v.mapped i)] ++ v.regs L i)

theorem pick (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) :
    Through P t R W M ((v.cycle L).body i) M (selected v L i) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have a0 := move (u.fixed (j:=0) args rfl (bool_lt v.adj)) (tailAddr_eq L.paramsAddr v.s.limbs 0)
  have a1 := move (u.fixed (j:=1) args rfl (bool_lt v.eval)) (tailAddr_eq L.paramsAddr v.s.limbs 1)
  have b := hi.trans (h.limit.trans (by decide : 2^62 < B))
  have q := u.modulus args h.shape b
  have inv := u.reciprocal args h.shape b
  have hj : rawJ v i = v.j i := mod_eq b h.shape.degree h.shape.small.2.2.1
  have j := congrArg some hj
  have sk := skipped h hj
  rcases h.shape.width with w|w
  · simp only [Input.cycle,selected,ite_eq_left w]
    have read := u.readAt (v:=v.s.matrix v.x) 0 rfl hi (j:=2) w (by decide)
    cases a : v.adj
    · have plain := congrArg some ((flag v.adj).trans (decide_eq_true a))
      have stay := congrArg some (sk.trans (decide_eq_true (.inr a)))
      have tw := congrArg some (show rawJ v i = v.twist i by simp [hj,Input.twist,Coord.twist,a])
      have val := congrArg some (show v.s.atWord v.x i = v.mapped i by simp [Input.mapped,a])
      refine through (path:=
        .block 13 [.load (L.inAddrs 0),.load (v.s.atWord v.x i),.load v.adj.toNat] (.branch true
        (.block 3 [] (.branch true .stop)))) (d.code t) ?_
      exact path%[6,u.input 0,3,read,a0,1,plain,3,stay,rfl,rfl,j,tw,val,kept% 17]
    · have plain := congrArg some ((flag v.adj).trans (decide_eq_false (by simp [a])))
      cases e : v.eval
      · have coeff := congrArg some ((flag v.eval).trans (decide_eq_true e))
        by_cases z : v.j i = 0
        · have stay := congrArg some (sk.trans (decide_eq_true (.inl z)))
          have tw := congrArg some (show rawJ v i = v.twist i by
            simp [hj,Input.twist,Coord.twist,a,e,z])
          have val := congrArg some (show v.s.atWord v.x i = v.mapped i by simp [Input.mapped,z])
          refine through (path:=
            .block 13 [.load (L.inAddrs 0),.load (v.s.atWord v.x i),.load v.adj.toNat]
            (.branch false (.block 2 [.load v.eval.toNat] (.branch true (.block 3 [] (.branch true
            .stop)))))) (d.code t) ?_
          exact path%[6,u.input 0,3,read,a0,1,plain,a1,1,coeff,3,stay,rfl,rfl,j,tw,val,kept% 17]
        · have stay := congrArg some (sk.trans (decide_eq_false (by simp [a,z])))
          have tw := congrArg some (negated h b a e z).1
          have val := congrArg some (negated h b a e z).2
          refine through (path:=
            .block 13 [.load (L.inAddrs 0),.load (v.s.atWord v.x i),.load v.adj.toNat]
            (.branch false (.block 2 [.load v.eval.toNat] (.branch true (.block 3 []
            (.branch false (.block 28 [.load (Barrett.reciprocal (v.s.q i)/B),.load (v.s.q i%B)]
            .stop))))))) (d.code t) ?_
          exact path%[6,u.input 0,3,read,a0,1,plain,a1,1,coeff,3,stay,17,inv,1,q,8,rfl,rfl,j,tw,
            val,kept% 17]
      · have coeff := congrArg some ((flag v.eval).trans (decide_eq_false (by simp [e])))
        have tw := congrArg some (flip h b a e)
        have val := congrArg some (show v.s.atWord v.x i = v.mapped i by simp [Input.mapped,e])
        refine through (path:=
          .block 13 [.load (L.inAddrs 0),.load (v.s.atWord v.x i),.load v.adj.toNat]
          (.branch false (.block 2 [.load v.eval.toNat] (.branch false (.block 2 [] (.branch true
          .stop)))))) (d.code t) ?_
        exact path%[6,u.input 0,3,read,a0,1,plain,a1,1,coeff,2,rfl,rfl,rfl,j,tw,val,kept% 17]
  · simp only [Input.cycle,selected,ite_eq_right (show v.s.width ≠ 4 by omega)]
    have read := u.readAt (v:=v.s.matrix v.x) 0 rfl hi (j:=3) w (by decide)
    cases a : v.adj
    · have plain := congrArg some ((flag v.adj).trans (decide_eq_true a))
      have stay := congrArg some (sk.trans (decide_eq_true (.inr a)))
      have tw := congrArg some (show rawJ v i = v.twist i by simp [hj,Input.twist,Coord.twist,a])
      have val := congrArg some (show v.s.atWord v.x i = v.mapped i by simp [Input.mapped,a])
      refine through (path:=
        .block 13 [.load (L.inAddrs 0),.load (v.s.atWord v.x i),.load v.adj.toNat] (.branch true
        (.block 3 [] (.branch true .stop)))) (d.code t) ?_
      exact path%[6,u.input 0,3,read,a0,1,plain,3,stay,rfl,rfl,j,tw,val,kept% 17]
    · have plain := congrArg some ((flag v.adj).trans (decide_eq_false (by simp [a])))
      cases e : v.eval
      · have coeff := congrArg some ((flag v.eval).trans (decide_eq_true e))
        by_cases z : v.j i = 0
        · have stay := congrArg some (sk.trans (decide_eq_true (.inl z)))
          have tw := congrArg some (show rawJ v i = v.twist i by
            simp [hj,Input.twist,Coord.twist,a,e,z])
          have val := congrArg some (show v.s.atWord v.x i = v.mapped i by simp [Input.mapped,z])
          refine through (path:=
            .block 13 [.load (L.inAddrs 0),.load (v.s.atWord v.x i),.load v.adj.toNat]
            (.branch false (.block 2 [.load v.eval.toNat] (.branch true (.block 3 [] (.branch true
            .stop)))))) (d.code t) ?_
          exact path%[6,u.input 0,3,read,a0,1,plain,a1,1,coeff,3,stay,rfl,rfl,j,tw,val,kept% 17]
        · have stay := congrArg some (sk.trans (decide_eq_false (by simp [a,z])))
          have tw := congrArg some (negated h b a e z).1
          have val := congrArg some (negated h b a e z).2
          refine through (path:=
            .block 13 [.load (L.inAddrs 0),.load (v.s.atWord v.x i),.load v.adj.toNat]
            (.branch false (.block 2 [.load v.eval.toNat] (.branch true (.block 3 []
            (.branch false (.block 28 [.load (Barrett.reciprocal (v.s.q i)/B),.load (v.s.q i%B)]
            .stop))))))) (d.code t) ?_
          exact path%[6,u.input 0,3,read,a0,1,plain,a1,1,coeff,3,stay,17,inv,1,q,8,rfl,rfl,j,tw,
            val,kept% 17]
      · have coeff := congrArg some ((flag v.eval).trans (decide_eq_false (by simp [e])))
        have tw := congrArg some (flip h b a e)
        have val := congrArg some (show v.s.atWord v.x i = v.mapped i by simp [Input.mapped,e])
        refine through (path:=
          .block 13 [.load (L.inAddrs 0),.load (v.s.atWord v.x i),.load v.adj.toNat]
          (.branch false (.block 2 [.load v.eval.toNat] (.branch false (.block 2 [] (.branch true
          .stop)))))) (d.code t) ?_
        exact path%[6,u.input 0,3,read,a0,1,plain,a1,1,coeff,2,rfl,rfl,rfl,j,tw,val,kept% 17]

def raw (v : Input) (i : ℕ) :=
  let p := divWord i v.s.stride (inverse v.s.stride)
  let poly := plus (divWord p v.s.cols (inverse v.s.cols))
    (low (modWord p v.s.cols (inverse v.s.cols)) v.s.rows)
  plus (plus (Coord.towerOffset i v.s.stride (v.j i)) (low poly v.s.stride)) (v.twist i)

theorem addr_eq (h : Valid v) (hi : i < v.s.count) : raw v i = v.dst i := by
  have b := hi.trans (h.limit.trans (by decide : 2^62 < B))
  have k := Coord.top b v.s.stride
  have col := h.shape.small.2.1
  have str := h.shape.small.2.2.2.2.1
  have j : v.j i ≤ i%v.s.stride := by
    have eq := Nat.mod_mod_of_dvd i (show v.s.degree ∣ v.s.stride from ⟨v.s.limbs,rfl⟩)
    rw [Input.j,← eq]
    exact Nat.mod_le ..
  have bound := (Coord.forward h.shape v.adj v.eval).bound _ hi
  calc
    raw v i = v.dst i%B := by
      simp only [raw,div_eq b h.shape.stride str,div_eq k h.shape.cols col,
        mod_eq k h.shape.cols col,Coord.tower_eq b h.shape.stride str j,plus_eq,low_eq,base,
        Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
      rw [Input.dst,Coord.transposed_eq]
      unfold Input.twist Input.j Coord.swap
      congr 1;ring
    _ = _ := Nat.mod_eq_of_lt (bound.trans (h.limit.trans (by decide : 2^62 < B)))

theorem body (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (own : ∀ l, bytes 6 (v.s.width*v.dst i) v.s.width l → W l) :
    Through P t R W M ((v.cycle L).body i) (Word.put M 6 (v.s.width*v.dst i) v.s.width (v.mapped i))
      ((v.cycle L).test v.call (plus i v.call.step)) := by
  let after := Word.put M 6 (v.s.width*v.dst i) v.s.width (v.mapped i)
  have bd : v.dst i < v.s.count := (Coord.forward h.shape v.adj v.eval).bound _ hi
  have eq := addr_eq h hi
  have out := (source (d.io t) r).output
  refine (pick h d hi r).chain ?_
  rcases h.shape.width with w|w
  · simp only [Input.cycle,selected,ite_eq_left w]
    have put := storeAt (d.io t) bd (j:=2) w (.inl rfl) own
      (sp:=.sp .global) (.inr rfl) M (v.mapped i)
    have ptr := congrArg (fun z => IntOp.ptr (L.outAddrs 0) z 2) eq
    rw [← ptr] at put
    refine through (path:=.block 31 [.load (L.outAddrs 0),.store after] .stop) (d.code t) ?_
    exact path%[24,out,3,put,2,rfl,rfl,kept% 18]
  · simp only [Input.cycle,selected,ite_eq_right (show v.s.width ≠ 4 by omega)]
    have put := storeAt (d.io t) bd (j:=3) w (.inr rfl) own
      (sp:=.sp .global) (.inr rfl) M (v.mapped i)
    have ptr := congrArg (fun z => IntOp.ptr (L.outAddrs 0) z 3) eq
    rw [← ptr] at put
    refine through (path:=.block 31 [.load (L.outAddrs 0),.store after] .stop) (d.code t) ?_
    exact path%[24,out,3,put,2,rfl,rfl,kept% 18]

theorem correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    v.call.Correct transposeArt v.value := by
  refine Invocation.certify (ntt:=false) transpose_ptx_decoded
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ rfl h.pos fits ?_
  intro P L d
  have a := Coord.forward h.shape v.adj v.eval
  have b := Coord.backward h.shape v.adj v.eval
  refine Cycle.map (v:=v.mapped) (dst:=v.dst) d rfl (valid v L) h.pos h.limit a.bound
    (fun hi hj => a.injective hi hj) b.surjective ?_
    (fun _ _ _ => boot h d) (fun _ _ hi _ _ _ => body h d hi)
  intro i hi
  have eq : v.src (v.dst i) = i := a.undo _ hi
  change _ = v.mapped (v.src (v.dst i)) % _
  rw [eq]
  rfl

end SigabaNeo.Lattices.GPU.Runtime.Transpose
