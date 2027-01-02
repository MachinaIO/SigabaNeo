import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileRootAddress

/-! # Staging the twiddles and their Shoup factors in both kernels -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}

namespace F
def tableDone (b : Plan) (d : Job) (t : b.Tiles) :=
  point 66 (initialRegs b d t)

theorem stageRoots (u : Ready false b d heap t.1) :
    let P := b.fast false heap
    Moves P t (d.read b) (copied b t.1 t.2) P.init (firstBuffer b d false heap)
      (header b d t) (tableDone b d t) := by
  have := u.h.exact
  obtain ⟨rA,wrA,srA,fA,wfA,sfA⟩ :=
    u.tablePair (t:=t) (i:=t.2.val) (by omega) rfl
  obtain ⟨rB,wrB,srB,fB,wfB,_⟩ :=
    u.tablePair (t:=t) (i:=t.2.val+b.m) (by omega) (next_eq u.h t.2)
  refine moves (C:=ntt_forward_kernel.body)
    (path:=.read (.block 9 [.load (d.roots (2*t.2.val))] .stop)
      (.send (cell t.1 (t.2.val+b.n)) true
        (.read (.block 5 [.load (factor d.toRow b.n (2*t.2.val))] .stop)
      (.send (cell t.1 (t.2.val+(b.n/2+b.n))) true
        (.read (.block 2 [] (.branch false (.block 7 [.load (d.roots (2*(t.2.val+b.m)))] .stop)))
      (.send (cell t.1 ((t.2.val+b.m)+b.n)) true
        (.read (.block 5 [.load (factor d.toRow b.n (2*(t.2.val+b.m)))] .stop)
      (.send (cell t.1 ((t.2.val+b.m)+(b.n/2+b.n))) false .stop)))))))) rfl (by intro l;simp only [TransferPath.writes,blank,or_false,copied,pairCells]) ?_
  exact path%[4,rA,4,rfl,wrA,srA,1,fA,3,rfl,wfA,sfA,2,congrArg some (notLast u.h t.2),3,rB,3,rfl,wrB,srB,1,fB,3,rfl,wfB,
    True.intro,rfl,kept% 14]

end F

namespace I
def tableDone (b : Plan) (d : Job) (t : b.Tiles) :=
  point 67 (initialRegs b d t)

theorem stageRoots (u : Ready true b d heap t.1) :
    let P := b.fast true heap
    Moves P t (d.read b) (copied b t.1 t.2) P.init (firstBuffer b d true heap)
      (header b d t) (tableDone b d t) := by
  have := u.h.exact
  obtain ⟨rA,wrA,srA,fA,wfA,sfA⟩ :=
    u.tablePair (t:=t) (i:=t.2.val) (by omega) rfl
  obtain ⟨rB,wrB,srB,fB,wfB,_⟩ :=
    u.tablePair (t:=t) (i:=t.2.val+b.m) (by omega) (next_eq u.h t.2)
  refine moves (C:=ntt_inverse_kernel.body)
    (path:=.read (.block 9 [.load (d.roots (2*t.2.val))] .stop)
      (.send (cell t.1 (t.2.val+b.n)) true
        (.read (.block 5 [.load (factor d.toRow b.n (2*t.2.val))] .stop)
      (.send (cell t.1 (t.2.val+(b.n/2+b.n))) true
        (.read (.block 2 [] (.branch false (.block 7 [.load (d.roots (2*(t.2.val+b.m)))] .stop)))
      (.send (cell t.1 ((t.2.val+b.m)+b.n)) true
        (.read (.block 5 [.load (factor d.toRow b.n (2*(t.2.val+b.m)))] .stop)
      (.send (cell t.1 ((t.2.val+b.m)+(b.n/2+b.n))) false .stop)))))))) rfl (by intro l;simp only [TransferPath.writes,blank,or_false,copied,pairCells]) ?_
  exact path%[4,rA,4,rfl,wrA,srA,1,fA,3,rfl,wfA,sfA,2,congrArg some (notLast u.h t.2),3,rB,3,rfl,wrB,srB,1,fB,3,rfl,wfB,
    True.intro,rfl,kept% 15]

end I

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
