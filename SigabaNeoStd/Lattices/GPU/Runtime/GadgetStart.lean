import SigabaNeoStd.Lattices.GPU.Runtime.GadgetArgs

namespace SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Gadget
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5900000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {f : Gadget} {P : Machine (v.call (.gadget f)).Id}
  {L : PtxHeapLayout 2 1} {R W : Loc → Prop} {M : Mem}
  {t : (v.call (.gadget f)).Id} {i k j b x : ℕ}

/-! Read the side, the message bit and the two decomposed row coordinates. -/

theorem valid (v : Input) (f : Gadget) (L : PtxHeapLayout 2 1) :
    (f.cycle v L).Valid (v.call (.gadget f)) code := ⟨rfl,rfl,.inr rfl,fun _ => kept% 20⟩

theorem boot (h : Valid v (.gadget f)) (d : Device (v.call (.gadget f)) P L code)
    (r : Accesses P.init P.init R) :
    Through P t R W P.init (v.selected L (.gadget f) t) P.init
      ((f.cycle v L).head (v.call (.gadget f)) ((v.call (.gadget f)).index t)) := by
  have u := source (d.io t) r
  have read := u.readAt (v:=v.left (.gadget f)) 0 rfl (i:=0) (show 0 < 1 by decide)
    (j:=3) rfl (by decide)
  have read := move read (show offset (L.inAddrs 0) 0 = IntOp.ptr (L.inAddrs 0) 0 3 by
    rw [offset_eq,Regs.ptr_eq,Nat.zero_mul])
  have side := congrArg some (mask_eq ((v.left (.gadget f)).get 0) (by decide : 1 ≤ 64))
  have cmp := Regs.guard (p:=v.call (.gadget f)) t h.size h.limit
  have ix := congrArg some (Regs.index t)
  have ct := congrArg some h.size
  have step := congrArg some (Regs.step (v.call (.gadget f)))
  rw [Cycle.head]
  split
  · rename_i active
    have take := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr active)))
    refine through (path:=.block 14 [.load (L.inAddrs 0),.load ((v.left (.gadget f)).get 0)]
      (.branch false (.block 5 [] .stop))) (d.code t) ?_
    exact path%[u.input 0,1,read,11,take,5,rfl,rfl,ix,ct,step,side,kept% 16]
  · rename_i idle
    have take := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    refine through (path:=.block 14 [.load (L.inAddrs 0),.load ((v.left (.gadget f)).get 0)]
      (.branch true .stop)) (d.code t) ?_
    exact path%[u.input 0,1,read,11,take,rfl,rfl,True.intro]

def ready (f : Gadget) (v : Input) (L : PtxHeapLayout 2 1) (i : ℕ) :=
  point 94 ([(82,f.message v i),(71,groupIndex v i),(94,v.s.limb i),
    (68,Reduction.residual (tower v i) v.s.limbs (inverse v.s.limbs)),
    (62,Reduction.residual (v.row i) v.terms (inverse v.terms))] ++ f.regs v L i)

theorem load (h : Valid v (.gadget f)) (d : Device (v.call (.gadget f)) P L code)
    (hi : i < v.s.count) (r : Accesses P.init M R) :
    Through P t R W M ((f.cycle v L).body i) M (f.ready v L i) := by
  have u := source (d.io t) r
  have args : (v.call (.gadget f)).params = v.s.params (v.args (.gadget f)) := rfl
  have idiv := u.viaTail (j:=2) args rfl (inverse_lt v.terms)
  rw [← tail_eq v L] at idiv
  have read := u.readAt (v:=v.right (.gadget f)) 1 rfl (msgIndex_lt h hi) (j:=3) rfl (by decide)
  have read := move read (congrArg (fun z => IntOp.ptr (L.inAddrs 1) z 3) (msgIndex_eq h hi))
  have tower := congrArg some (congrArg
    (fun z => Reduction.residual z v.s.limbs (inverse v.s.limbs)) (tower_eq h hi))
  have row := congrArg some (congrArg
    (fun z => Reduction.residual z v.terms (inverse v.terms)) (row_eq h hi))
  have limb := congrArg some (Regs.limb h.shape (h.small hi))
  refine through (path:=
    .block 48 [.load (inverse v.terms),.load (L.inAddrs 1),.load (f.message v i)]
    .stop) (d.code t) ?_
  exact path%[12,idiv,18,u.input 1,3,read,12,rfl,rfl,rfl,congrArg some (groupIndex_eq h hi),limb,
    tower,row,kept% 20]

def skipWord (f : Gadget) (v : Input) (i : ℕ) :=
  let b := AluOp.apply (.setp .eq 64 false) [mask (f.message v i) 1,1]
  let s := AluOp.apply (.setp .eq 64 true) [mask (groupIndex v i) 1,f.side v]
  IntOp.either (AluOp.apply (.not 1) [b]) s

theorem side_lt (v : Input) (f : Gadget) : f.side v < B :=
  (Nat.mod_lt _ (show 0 < 2 by decide)).trans (by decide)

theorem skip_eq (f : Gadget) (v : Input) (i : ℕ) :
    IntOp.taken (f.skipWord v i) = f.skip v i := by
  have low (x : ℕ) : mask x 1 = x%2 := mask_eq x (by decide : 1 ≤ 64)
  have bit (x : ℕ) : AluOp.apply (.not 1) [AluOp.apply (.setp .eq 64 false) [x%2,1]] =
      IntOp.bit (decide (x%2 ≠ 1)) := by
    have c : x%2 = 0 ∨ x%2 = 1 := by omega
    rcases c with c|c <;> rw [c] <;> rfl
  rw [skipWord,low,low,bit,eq64 (by omega) (side_lt v f),IntOp.either_eq,IntOp.taken_bit]
  rfl

theorem offZero (h : Valid v (.gadget f)) (hi : i < v.s.count) :
    let z := Reduction.residual i v.s.degree (inverse v.s.degree)
    let c := IntOp.choose 0 v.s.degree (IntOp.ltU 64 z v.s.degree)
    IntOp.taken (AluOp.apply (.setp .ne 64 true) [z,c]) = decide (v.s.j i ≠ 0) := by
  intro z c
  have b : z < B := Mod64.minus_lt ..
  have lim := h.shape.small.2.2.1
  have l : c < B := by
    unfold c
    rw [IntOp.ltU_eq b lim,IntOp.choose_eq]
    split <;> omega
  have eq : minus z c = v.s.j i := mod_eq (h.small hi) h.shape.degree lim
  rw [ne64 b l,IntOp.taken_bit,← eq,minus_eq _ _ (by unfold DoubleWord.base;omega),Bool.eq_iff_iff]
  simp only [decide_eq_true_eq,ne_eq,DoubleWord.base]
  omega

end SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Gadget
