import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttPairRead
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttEnter

/-! # Inverse butterfly, including the two independent word stores -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform SigabaNeo.Lattices.NTT

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}


def Frame.invRest (b : Plan) (d : Job) (t : b.Lanes) (j i : ℕ) : Bindings :=
  (188,d.difference b j i)::(138,b.pairPtr t.1 j i true)::(133,test b.w)::
    (126,i)::common b d t (2^j)

def Frame.bothInv (b : Plan) (d : Job) (t : b.Lanes) (j i : ℕ) :=
  point 252 ((194,d.total b j i)::(132,b.pairPtr t.1 j i false)::Frame.invRest b d t j i)

theorem pairLocations :
    d.pairAt b (b.gap j) i =
      fun l => d.output.cell b.w (b.posAt j i false) l ∨ d.output.cell b.w (b.posAt j i true) l := by
  funext l
  exact propext ⟨fun ⟨a,h⟩ => by cases a; exact .inl h; exact .inr h,
    fun h => h.elim (fun x => ⟨false,x⟩) (fun x => ⟨true,x⟩)⟩

theorem pairInvCalc (u : Setup b d heap t.1) (hj : j < b.n.log2) (hi : i < b.n/2)
    (inv : b.inv = true) :
    let M := d.stageAt b heap j
    Through (b.prog heap) t (d.pairRead b j i) blank M (Frame.invPass b d t (2^j) i) M
      (Frame.bothInv b d t j i) := by
  let M := d.stageAt b heap j
  have lt : b.expAt j i < b.n := (u.valid.split hj).exponent_lt u.valid.pos i
  have load : Through (b.prog heap) t (d.pairRead b j i) blank M (Frame.pairInv b d t j i) M
      (Frame.inversePairIn b d t (2^j) i (b.pairPtr t.1 j i false) (b.pairPtr t.1 j i true)
        (d.value b j i false) (d.value b j i true) (d.roots (b.expAt j i))
        (d.roots (b.n+b.expAt j i))) := by
    obtain ⟨x,y⟩ := u.twiddles (t:=t) hj i (R:=d.pairRead b j i) (fun _ => .inl)
    refine through (C:=transform_kernel.body)
      (path:=.block 7 [.load (d.roots (b.expAt j i)),.load (d.roots (b.n+b.expAt j i))] .stop) rfl ?_
    exact path%[3,x,1,y,1,rfl,rfl,kept% 30]
  have mul : Through (b.prog heap) t (d.pairRead b j i) blank M
      (Frame.invPass b d t (2^j) i) M
      (Frame.inversePairOut b d t (2^j) i (b.pairPtr t.1 j i false) (b.pairPtr t.1 j i true)
        (d.value b j i false) (d.weighted b j i)) := by
    rw [Job.weighted,ite_eq_left inv]
    exact ((pairInvRead u hj hi).chain load).chain (inversePair u.args.bound
      (u.val64 _ j) (u.root_lt (by omega)) (u.root_lt (by omega)) heap t _ _ _ _ _)
  refine mul.chain ?_
  refine through (C:=transform_kernel.body) (path:=.block 10 [] .stop) rfl ?_
  exact path%[10,rfl,rfl,congrArg some (sum64_eq (u.weight_lt j i) _ u.args.bound),rfl,
    congrArg some (sub64_eq (u.val64 _ j) (u.weight_lt j i) d.p),kept% 24]

theorem pairInvSend (u : Setup b d heap t.1) (hj : j < b.n.log2) (hi : i < b.n/2)
    (inv : b.inv = true) :
    Sends (b.prog heap) t (d.pairAt b (b.gap j) i) (d.stageAt b heap j) (d.stageAt b heap (j+1))
      (Frame.bothInv b d t j i) (Frame.next b d t j i) := by
  have h := u.valid
  rw [pairLocations,Frame.next,ite_eq_left inv]
  refine Sends.follow (y:=point 257 (Frame.invRest b d t j i)) ?_ ?_
  · have lim := u.dst_lt ((h.split hj).inside hi false)
    have wr := u.pairStore (t:=t) hj hi false (x:=d.total b j i) rfl
    write_word b h lim wr 132 194 254 256 (b.pairPtr t.1 j i false) (d.total b j i)
      (Frame.invRest b d t j i) 25
  · have lim := u.dst_lt ((h.split hj).inside hi true)
    have wr := u.pairStore (t:=t) hj hi true (x:=d.difference b j i)
      (by simp only [Row.pair,Job.difference,Job.weighted,inv,ite_true])
    write_word b h lim wr 138 188 259 261 (b.pairPtr t.1 j i true) (d.difference b j i)
      ((126,i)::Frame.common b d t (2^j)) 22


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
