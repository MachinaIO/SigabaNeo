import SigabaNeoStd.Lattices.GPU.Runtime.DecomposeBoot

namespace SigabaNeo.Lattices.GPU.Runtime.Decompose
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7200000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {d k j z : ℕ}

/-! Locate one retained coefficient and select its signed representative. -/
def polyReg (v : Input) (i : ℕ) :=
  divWord (divWord i v.s.degree (inverse v.s.degree)) v.retained (inverse v.retained)
def slotReg (v : Input) (i : ℕ) :=
  modWord (divWord i v.s.degree (inverse v.s.degree)) v.retained (inverse v.retained)
def jReg (v : Input) (i : ℕ) := modWord i v.s.degree (inverse v.s.degree)
def srcReg (v : Input) (i : ℕ) :=
  plus (low (plus (low (polyReg v i) v.s.limbs) (v.l i)) v.s.degree) (jReg v i)
def lookup (v : Input) (param i : ℕ) :=
  offset (plus param (scaled (plus (plus (low v.s.limbs 3) 20) (slotReg v i)) 3)) 0

theorem coordinates (h : Valid v) (hi : i < v.work) :
    polyReg v i = v.poly i ∧ slotReg v i = v.r i ∧ jReg v i = v.s.j i := by
  have b : i < B := hi.trans (h.limit.trans (by decide))
  have y := (Nat.div_le_self i v.s.degree).trans_lt b
  have c := h.shape.small.2.2.1
  simp only [polyReg,slotReg,jReg,div_eq b h.shape.degree c,mod_eq b h.shape.degree c,
    mod_eq y h.retained h.fields.1,div_eq y h.retained h.fields.1]
  exact ⟨rfl,rfl,rfl⟩

theorem src_eq (h : Valid v) (hi : i < v.work) : srcReg v i = v.src i := by
  obtain ⟨p,_,j⟩ := coordinates h hi
  simp only [srcReg,p,j,low_eq,plus_eq,base,Nat.mod_add_mod,Nat.mod_mul_mod]
  exact Nat.mod_eq_of_lt ((h.src hi).trans (h.shape.bound.trans (by decide : 2^62 < B)))

theorem lookup_eq (h : Valid v) (hi : i < v.work) (param : ℕ) :
    lookup v param i = offset param (8*(9+3*v.s.limbs+(11+v.r i))) := by
  simp only [lookup,(coordinates h hi).2.1,offset_eq,plus_eq,scaled_eq (by decide : 3 ≤ 64),
    low_eq,base,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod,Nat.add_zero,Nat.mod_mod]
  congr 1;ring

theorem read (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (r : Accesses P.init M R) :
    Through P t R W M ((v.cycle L).body i) M (v.start L i) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have pos : v.args[11+v.r i]? = some (v.l i) := by
    rw [Input.args,List.getElem?_append_left (by simp;have := h.r i;omega),List.getElem?_append_right (by simp)]
    simp [Input.l,h.r i]
  have idx := move (u.arg args pos ((h.l i).trans h.shape.small.2.2.2.1)) (lookup_eq h hi _)
  have q := u.field args (h.l i) rfl
  have load (j : ℕ) (w : v.s.width = 2^j) (b : j ≤ 3) :=
    move (u.genericAt (j:=j) (v:=v.s.matrix v.x) 0 rfl (h.src hi) w b)
      (congrArg (fun a => IntOp.ptr (L.inAddrs 0) a j) (src_eq h hi))
  obtain ⟨p,a,j⟩ := coordinates h hi
  rcases h.shape.width with w|w
  · have take := congrArg some ((isFour h.shape.width_lt).trans (decide_eq_true w))
    refine through (path:=.block 31 [.load (v.l i),.load (v.q i%B),.load (L.inAddrs 0)]
      (.branch true (.block 3 [.load (v.s.atWord v.x (v.src i))] (.branch true
      .stop)))) (d.code t) ?_
    exact path%[21,idx,2,q,u.input 0,5,take,2,load 2 w (by decide),rfl,rfl,rfl,rfl,rfl,rfl,
      congrArg some p,congrArg some a,congrArg some j,kept% 26]
  · have take := congrArg some ((isFour h.shape.width_lt).trans (decide_eq_false (by omega)))
    refine through (path:=.block 31 [.load (v.l i),.load (v.q i%B),.load (L.inAddrs 0)]
      (.branch false (.branch true (.block 3 [.load (v.s.atWord v.x (v.src i))]
      .stop)))) (d.code t) ?_
    exact path%[21,idx,2,q,u.input 0,5,take,rfl,2,load 3 w (by decide),rfl,rfl,rfl,rfl,rfl,
      congrArg some p,congrArg some a,congrArg some j,kept% 26]

def rawAt (v : Input) (L : PtxHeapLayout 1 1) (i : ℕ) :=
  point 98 ([(96,v.raw i),(73,v.q i%B)] ++ v.origin L i)

theorem center (h : Valid v) (d : Device v.call P L code) (i : ℕ)
    (r : Accesses P.init M R) :
    Through P t R W M (v.start L i) M (v.centered L i) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have mu := u.mu args (h.l i) rfl
  have eq := congrArg some (norm_eq (h.shape.at_lt v.x (v.src i)) (h.q i).1 (h.q i).2)
  refine Through.chain (N:=M) (z:=rawAt v L i) ?_ ?_
  ·
    refine through (path:=.block 12 [.load (Barrett.reciprocal (v.q i)/B)] .stop) (d.code t) ?_
    exact path%[5,mu,6,rfl,rfl,eq,kept% 30]
  ·
    refine through (path:=.block 8 [] .stop) (d.code t) ?_
    exact path%[8,rfl,rfl,congrArg some (diff_eq h i),congrArg some (negPred_eq h i),kept% 29]

private theorem exactSeed (h : Valid v) (i : ℕ) (hs : v.shift ≠ 0) :
    let n := v.shiftWord
    let t := AluOp.apply (.add 64) [n,18446744073709551615]
    let b := AluOp.apply .selp [1,0,IntOp.bit (v.negative i)]
    let x := AluOp.apply (.sub 64) [v.magnitude i,b]
    let hi := AluOp.apply (.shr 64 false) [x,AluOp.apply (.cvt 32 64 false) [n]]
    let lo := AluOp.apply (.shr 64 false) [x,AluOp.apply (.cvt 32 64 false) [t]]
    let a := AluOp.apply .selp [AluOp.apply (.and 64) [lo,1],0,
      AluOp.apply (.setp .lt 64 false) [n,65]]
    let c := AluOp.apply .selp [hi,0,AluOp.apply (.setp .lt 64 false) [n,64]]
    AluOp.apply (.add 64) [a,c] = v.seed i := by
  simpa only [Input.shiftRound,shr,mask,IntOp.choose,IntOp.ltU,plus,minus] using seed_eq h i hs

theorem round (h : Valid v) (d : Device v.call P L code) (i : ℕ) :
    Through P t R W M (v.centered L i) M (v.roundedAt L i) := by
  have cmp := zero64 (shift_lt v)
  by_cases z : v.shift = 0
  · have take := congrArg some (cmp.trans (decide_eq_true (by simp [Input.shiftWord,z])))
    have e : v.magnitude i = v.seed i := by simp [Input.seed,z]
    refine through (path:=.block 1 [] (.branch true .stop)) (d.code t) ?_
    exact path%[1,take,rfl,rfl,congrArg some e,kept% 30]
  · have take := congrArg some (cmp.trans (decide_eq_false (by unfold Input.shiftWord;omega)))
    refine through (path:=.block 1 [] (.branch false (.block 13 [] .stop))) (d.code t) ?_
    exact path%[1,take,13,rfl,rfl,congrArg some (exactSeed h i z),kept% 30]

end SigabaNeo.Lattices.GPU.Runtime.Decompose
