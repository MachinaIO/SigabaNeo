import SigabaNeoStd.Lattices.GPU.Runtime.NttState

namespace SigabaNeo.Lattices.GPU.Runtime.Ntt
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 9000000

open Regs Reduction DoubleWord BitOps SigabaNeo.Lattices.NTT
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {p j k m n a y : ℕ} {N : Mem} {s z : Thread}

open IntOp
variable {c : v.BlockId}

theorem rows_eq (h : Valid v) :
    low (low v.s.cols v.s.rows) v.s.limbs = v.rows := by
  simp only [low_eq,Nat.mod_mul_mod]
  rw [Nat.mul_comm v.s.cols]
  exact Nat.mod_eq_of_lt (h.rows.trans (by decide : 2^62 < B))

theorem start_m (h : Valid v) :
    IntOp.choose (shr v.n 1) 1 (AluOp.apply (.setp .ne 64 true) [v.inv.toNat,0]) = v.m 0 := by
  rw [nzFlag,choose_eq,h.first,Input.m,pow_zero,mul_one]

theorem initial_test (h : Valid v) :
    AluOp.apply (.not 1) [continuing
      (IntOp.choose (shr v.n 1) 1 (AluOp.apply (.setp .ne 64 true) [v.inv.toNat,0])) v.n] =
      bit (!decide (0 < v.n.log2)) := by
  rw [start_m h,continuing_eq h (Nat.zero_le _),negFlag]

theorem boot (h : Valid v) (d : Device v.call P L code true)
    (r : Accesses P.init M R) :
    Through P t R W M (v.call.start t true) M (v.nextRow L t t.1.val) := by
  have row := (v.firstRow t.1).1
  have cl : t.1.val < 2^32 := by have := t.1.isLt;have := v.call.grid.toNat_lt;omega
  have tl : t.2.val < 2^32 := by have := t.2.isLt;omega
  have u := Regs.source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have p0 := r.get (d.io t).params
  have p1 := r.get (d.io t).inputs
  have p2 := r.get (d.io t).outputs
  have rows := u.header args (j:=0) rfl h.shape.small.1
  have cols := u.header args (j:=1) rfl h.shape.small.2.1
  have degree := u.header args (j:=2) rfl h.n64
  have limbs := u.header args (j:=3) rfl h.shape.small.2.2.2.1
  have word := u.header args (j:=4) rfl h.shape.width_lt
  have il := u.header args (j:=7) rfl (inverse_lt v.s.limbs)
  have inv := u.byScale args (j:=0) (by simp [Input.args]) (bool_lt v.inv)
  have small := h.rows.trans (by decide : 2^62 < B)
  have test : IntOp.taken (AluOp.apply (.setp .le 64 false)
      [low (low v.s.cols v.s.rows) v.s.limbs,IntOp.extend t.1.val]) = false := by
    rw [rows_eq h,extend_eq cl,leWord small (by omega),taken_bit,decide_eq_false (not_le.mpr row)]
  have take := congrArg some test
  have near : AluOp.apply (.setp .le 64 false) [v.n,IntOp.extend t.2.val] =
      bit (decide (v.n ≤ t.2.val)) := by
    rw [extend_eq tl,leWord h.n64 (by omega)]
  have skip := congrArg some (show either
      (AluOp.apply (.setp .le 64 false) [v.n,IntOp.extend t.2.val])
      (AluOp.apply (.setp .eq 64 true) [v.inv.toNat,0]) =
      bit (decide (v.n ≤ t.2.val) || !v.inv) by rw [near,eqFlag,either_eq])
  have grid := congrArg some (extend_eq (show v.call.blocks < 2^32 by have := v.call.blocks_lt;omega))
  have digits := congrArg some (BitReverse.count_raw v.n)
  rw [Input.nextRow,ite_eq_left row]
  refine through (path:=
    .block 17 [.load L.paramsAddr,.load L.inViewsDescAddr,.load L.outViewsDescAddr,.load v.s.degree,.load v.s.limbs,.load v.inv.toNat,.load v.s.cols,.load v.s.rows]
    (.branch false (.block 25 [.load (inverse v.s.limbs),.load v.s.width] .stop))) (d.code t) ?_
  exact path%[p0,p1,p2,1,degree,limbs,3,inv,2,cols,rows,3,take,il,1,word,22,rfl,rfl,
    congrArg some (extend_eq cl),rfl,rfl,rfl,rfl,congrArg some (rows_eq h),rfl,
    congrArg some (nzFlag v.inv),rfl,rfl,rfl,congrArg some (extend_eq tl),rfl,
    congrArg some h.first,congrArg some (start_m h),congrArg some near,grid,
    congrArg some (eqFlag v.inv),skip,rfl,congrArg some (initial_test h),digits,True.intro]

end SigabaNeo.Lattices.GPU.Runtime.Ntt
