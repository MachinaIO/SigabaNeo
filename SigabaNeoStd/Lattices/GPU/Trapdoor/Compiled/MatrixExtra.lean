import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixGather

/-! # Optional third operand of the strided matrix product -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k p : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}

theorem lastParam (l : Loc) (h : Word.Param l) : d.collect b c l := .inl (.inl h)

theorem viewPtr (h : b.Valid) (c : b.Index) (a : ℕ) (ha : a ≤ 1048576) :
    (a+extend (b.z c)*48%2^64)%2^64 = a+b.field c := by
  have := h.z16 c
  rw [Nat.add_mod_mod,extend_eq (by omega),Plan.field]
  omega

theorem Setup.extra (u : Setup b d heap t.1) (a : Middle b d heap t.1 M)
    (lead : leader b t) (acc : b.acc = true) :
    let x := d.extra (xLane t.2)
    Load ((b.prog heap).env t) (d.collect b t.1) M .generic d.a.w
      (d.a.ptr (b.row t.1) (b.col t.1) (coord b t)) x.value := by
  have ok : ∀ l, (d.extra (xLane t.2)).bytes d.a.w l → d.input b t.1 l :=
    fun _ h => .inr ⟨_,lead.2,.inr ⟨acc,h⟩⟩
  exact Entry.read u (u.layout.extra acc).size (u.layout.addend acc _ lead.2)
    (Word.At.agree (u.data.addend acc _ lead.2) (fun _ x => (a.1 _ (ok _ x)).symm))
    (fun _ x => .inl (ok _ x))

def Frame.fused (b : Plan) (d : Job) (t : b.Lanes) :=
  point 762 (Frame.output b d t (d.sum b (xLane t.2)))

theorem readExtra (u : Setup b d heap t.1) (a : Middle b d heap t.1 M)
    (lead : leader b t) (acc : b.acc = true) :
    Through (b.prog heap) t (d.collect b t.1) blank M
      (point 739 ((561,1048576+b.field t.1)::Frame.output b d t (d.product b (xLane t.2)))) M
      (point 756 ((574,(d.extra (xLane t.2)).value)::Frame.output b d t (d.product b (xLane t.2)))) := by
  have r := (u.args (t:=t) (fun _ h => a.1 _ (.inl h))).extra acc
  have eq := u.param (a:=1048576) (by decide)
  have sz := (u.layout.extra acc).size
  have g := eq32_iff (show d.a.w < 2^32 by omega) (show 4 < 2^32 by decide)
  have ld := u.extra a lead acc
  have ptr := d.a.read_at (b.row t.1) (b.col t.1) (coord b t)
  let args : List Scalar.Access := [.load d.a.row,.load d.a.addr,.load d.a.col,.load d.a.inc,.load d.a.w]
  by_cases small : d.a.w = 4
  · refine through (C:=raw_matrix_mul_kernel.body)
      (path:=.block 12 args (.branch true (.block 1 [.load (d.extra (xLane t.2)).value]
        (.branch true .stop)))) rfl ?_
    exact path%[useParam r.row lastParam (eq 8 (by decide)),1,useParam r.base lastParam (eq 0 (by decide)),
      1,useParam r.col lastParam (eq 16 (by decide)),2,useParam r.step lastParam (eq 24 (by decide)),
      2,useParam r.size lastParam (eq 32 (by decide)),1,congrArg some (g.trans (decide_eq_true small)),
      readAt ld small ptr,rfl,rfl,rfl,kept% 11]
  · refine through (C:=raw_matrix_mul_kernel.body)
      (path:=.block 12 args (.branch false (.branch true
        (.block 1 [.load (d.extra (xLane t.2)).value] .stop)))) rfl ?_
    exact path%[useParam r.row lastParam (eq 8 (by decide)),1,useParam r.base lastParam (eq 0 (by decide)),
      1,useParam r.col lastParam (eq 16 (by decide)),2,useParam r.step lastParam (eq 24 (by decide)),
      2,useParam r.size lastParam (eq 32 (by decide)),1,congrArg some (g.trans (decide_eq_false small)),
      rfl,readAt ld (sz.resolve_left small) ptr,rfl,rfl,kept% 11]

theorem addExtra (u : Setup b d heap t.1) (a : Middle b d heap t.1 M) (lead : leader b t) :
    Through (b.prog heap) t (d.collect b t.1) blank M (Frame.product b d t) M
      (Frame.fused b d t) := by
  have g := taken_bit (!b.acc)
  by_cases acc : b.acc = true
  · refine Through.chain ?_ ((readExtra u a lead acc).chain ?_)
    · refine through (C:=raw_matrix_mul_kernel.body)
        (path:=.branch false (.block 5 [] .stop)) rfl ?_
      exact path%[congrArg some (g.trans (by simp [acc])),5,rfl,rfl,
        congrArg some (viewPtr u.valid t.1 1048576 (by decide)),kept% 10]
    · have lt := Entry.lt (u.data.addend acc _ lead.2) (u.layout.extra acc).size
      have hp : d.product b (xLane t.2) < 2^64 := Ntt.sum64_lt ..
      rw [Frame.fused,Job.sum,ite_eq_left acc]
      refine through (C:=raw_matrix_mul_kernel.body) (path:=.block 6 [] .stop) rfl ?_
      exact path%[6,rfl,rfl,congrArg some (sumSwap hp lt u.bound),kept% 9]
  · rw [Frame.fused,Job.sum,ite_eq_right acc]
    refine through (C:=raw_matrix_mul_kernel.body) (path:=.branch true .stop) rfl ?_
    exact path%[congrArg some (g.trans (by simp [acc])),rfl,rfl,kept% 10]


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
