import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixExtra

/-! # The final store by an active lane in the first row -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k p : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}

def Frame.dest (b : Plan) (d : Job) (t : b.Lanes) :=
  point 780 [(597,bit (Cmp.eq.on 32 true d.o.w 4)),(555,d.sum b (xLane t.2)),
    (595,d.o.ptr (b.row t.1) (b.col t.1) (coord b t))]

theorem address (u : Setup b d heap t.1) (a : Middle b d heap t.1 M) :
    Through (b.prog heap) t (d.collect b t.1) blank M (Frame.fused b d t) M
      (Frame.dest b d t) := by
  have r := (u.args (t:=t) (fun _ h => a.1 _ (.inl h))).dst
  have rel (i : ℕ) (hi : i ≤ 40) :
      ofInt 64 ((↑(((786432+extend (b.z t.1)*48%2^64)%2^64+40)%2^64:ℕ):ℤ)+((i:ℤ)-40))
        = 786432+b.field t.1+i := by
    have := u.valid.z16 t.1
    rw [viewPtr u.valid t.1 _ (by decide),Nat.mod_eq_of_lt (by unfold Plan.field; omega)]
    exact param_pos (by omega) (by unfold Plan.field; omega)
  refine through (C:=raw_matrix_mul_kernel.body)
    (path:=.block 18 [.load d.o.row,.load d.o.addr,.load d.o.col,.load d.o.inc,.load d.o.w] .stop)
    rfl ?_
  exact path%[6,useParam r.row lastParam (rel 8 (by decide)),1,
    useParam r.base lastParam (rel 0 (by decide)),1,useParam r.col lastParam (rel 16 (by decide)),2,
    useParam r.step lastParam (rel 24 (by decide)),2,useParam r.size lastParam (rel 32 (by decide)),
    1,rfl,rfl,rfl,rfl,congrArg some (d.o.address (b.row t.1) (b.col t.1) (coord b t)),True.intro]

def Job.Output (d : Job) (b : Plan) (c : b.Index) (N : Mem) :=
  d.output.holds N d.o.w (b.extent c) (d.result b)

private theorem widthStore {w k a v : ℕ} (wr : Store e N .generic w a v R) (eq : w = k) :
    Store e N .generic k a v R := eq ▸ wr

theorem put (u : Setup b d heap t.1) (lead : leader b t) (out : d.Output b t.1 N)
    (s : Thread) (live : Live s (Frame.dest b d t)) :
    ∃ z, Lane (b.prog heap) t blank M N s z (d.output.cell d.o.w (xLane t.2)) ∧
      Live z (point 787 []) := by
  have sz := u.layout.dst.size
  have pos : 0 < d.o.w := by omega
  have loc := Region.generic (ℓ:=b.call heap) u.layout.target u.placed u.adm ordinary rfl t.1 t.2 pos lead.2
  have wr := (out _ lead.2).storeLow (v:=d.sum b (xLane t.2)) loc
  have eq := u.target lead.2
  have ptr := (disp_eq (eq.trans_lt (u.layout.target.lt u.placed pos lead.2))).trans eq
  have g := eq32_iff (show d.o.w < 2^32 by omega) (show 4 < 2^32 by decide)
  let keep : Bindings := [(555,d.sum b (xLane t.2)),(595,d.o.ptr (b.row t.1) (b.col t.1) (coord b t))]
  let P := b.prog heap
  by_cases small : d.o.w = 4
  · have pre : Through P t blank blank M (Frame.dest b d t) M (point 782 keep) := by
      refine through (C:=raw_matrix_mul_kernel.body) (path:=.branch true .stop) rfl ?_
      exact path%[congrArg some (g.trans (decide_eq_true small)),rfl,rfl,kept% 2]
    have tail : Through P t blank blank M (point 783 []) M (point 787 []) := by
      refine through (C:=raw_matrix_mul_kernel.body) (path:=.branch true .exit) rfl ?_
      exact path%[rfl,rfl,rfl,rfl,True.intro]
    refine pre.send (Sends.thenPure ?_ tail) live
    exact Sends.single (ptr:=.disp 595 64 0) (val:=.reg 555) rfl (congrArg some ptr)
      rfl (widthStore wr small) rfl True.intro
  · have pre : Through P t blank blank M (Frame.dest b d t) M (point 784 keep) := by
      refine through (C:=raw_matrix_mul_kernel.body) (path:=.branch false (.branch true .stop)) rfl ?_
      exact path%[congrArg some (g.trans (decide_eq_false small)),rfl,rfl,rfl,kept% 2]
    have tail : Through P t blank blank M (point 785 []) M (point 787 []) := by
      refine through (C:=raw_matrix_mul_kernel.body) (path:=.exit) rfl ?_
      exact path%[rfl,rfl,rfl,True.intro]
    refine pre.send (Sends.thenPure ?_ tail) live
    exact Sends.single (ptr:=.disp 595 64 0) (val:=.reg 555) rfl (congrArg some ptr)
      rfl (widthStore wr (sz.resolve_left small)) rfl True.intro


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
