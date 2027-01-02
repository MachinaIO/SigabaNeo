import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttPairRead
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttEnter

/-! # Forward butterfly with a table read between stores -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform SigabaNeo.Lattices.NTT

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}


def Frame.fwdRest (b : Plan) (d : Job) (t : b.Lanes) (j i : ℕ) : Bindings :=
  (213,d.difference b j i)::(197,i%b.gap j)::(208,b.pairPtr t.1 j i true)::
    (203,test b.w)::(196,i)::common b d t (2^j)

def Frame.bothFwd (b : Plan) (d : Job) (t : b.Lanes) (j i : ℕ) :=
  point 298 ((219,d.total b j i)::(202,b.pairPtr t.1 j i false)::Frame.fwdRest b d t j i)

theorem pairFwdFirst (u : Setup b d heap t.1) (hj : j < b.n.log2) (hi : i < b.n/2)
    (fwd : b.inv = false) (s : Thread) (live : Live s (Frame.fwdPass b d t (2^j) i)) :
    ∃ z, Lane (b.prog heap) t (d.pairRead b j i) (d.stageAt b heap j) (d.stageAt b heap (j+1))
      s z (d.output.cell b.w (b.posAt j i false)) ∧ Live z (point 303 (Frame.fwdRest b d t j i)) := by
  have h := u.valid
  refine ((pairFwdRead u hj hi).chain (u:=Frame.bothFwd b d t j i) ?_).send ?_ live
  · have eq : d.weighted b j i = d.value b j i true := by rw [Job.weighted,ite_eq_right (by simp [fwd])]
    have sum := sum64_eq (u.weight_lt j i) (d.value b j i false) u.args.bound
    have sub := sub64_eq (u.val64 (b.posAt j i false) j) (u.weight_lt j i) d.p
    rw [eq] at sum sub
    refine through (C:=transform_kernel.body) (path:=.block 10 [] .stop) rfl ?_
    exact path%[10,rfl,rfl,congrArg some (show sum64 (d.value b j i true)
        (d.value b j i false) d.p = d.total b j i by rw [Job.total,eq,sum]),
      rfl,congrArg some (show sub64 (d.value b j i false) (d.value b j i true) d.p =
        d.difference b j i by rw [Job.difference,eq]; exact sub),kept% 25]
  · have lim := u.dst_lt ((h.split hj).inside hi false)
    have wr := u.pairStore (t:=t) hj hi false (x:=d.total b j i) rfl
    write_word b h lim wr 202 219 300 302 (b.pairPtr t.1 j i false) (d.total b j i)
      (Frame.fwdRest b d t j i) 26

theorem pairFwdLast (u : Setup b d heap t.1) (hj : j < b.n.log2) (hi : i < b.n/2)
    (fwd : b.inv = false) (s : Thread) (live : Live s (point 303 (Frame.fwdRest b d t j i))) :
    ∃ z, Lane (b.prog heap) t (d.readOnly b) (d.stageAt b heap j) (d.stageAt b heap (j+1))
      s z (d.output.cell b.w (b.posAt j i true)) ∧ Live z (Frame.next b d t j i) := by
  have h := u.valid
  let M := d.stageAt b heap j
  have lt : b.expAt j i < b.n := (h.split hj).exponent_lt h.pos i
  have load : Through (b.prog heap) t (d.readOnly b) blank M (point 303 (Frame.fwdRest b d t j i)) M
      (Frame.forwardPairIn b d t (2^j) i (b.pairPtr t.1 j i true) (d.difference b j i)
        (d.roots (b.expAt j i)) (d.roots (b.n+b.expAt j i))) := by
    obtain ⟨x,y⟩ := u.twiddles (t:=t) hj i (R:=d.readOnly b) (fun _ => id)
    refine through (C:=transform_kernel.body)
      (path:=.block 7 [.load (d.roots (b.expAt j i)),.load (d.roots (b.n+b.expAt j i))] .stop) rfl ?_
    exact path%[4,x,1,y,rfl,rfl,kept% 28]
  have lim := u.dst_lt ((h.split hj).inside hi true)
  let v := d.twist b.n (d.difference b j i) (b.expAt j i)
  have wr := u.pairStore (t:=t) hj hi true (x:=v)
    (by simp only [v,Row.pair,Job.difference,Job.weighted,fwd,Bool.false_eq_true,ite_true,ite_false])
  rw [Frame.next,ite_eq_right (by simp [fwd])]
  refine (load.chain (forwardPair u.args.bound (sub64_lt ..) (u.root_lt (by omega))
    (u.root_lt (by omega)) heap t _ _ _)).send ?_ live
  write_word b h lim wr 208 241 361 363 (b.pairPtr t.1 j i true) v
    ((196,i)::Frame.common b d t (2^j)) 22


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
