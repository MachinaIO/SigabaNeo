import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteFetch
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DrawAddress

/-! # The leader's atomic maximum in the aligned status field -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Warp64 Ballot

set_option maxRecDepth 24576
set_option maxHeartbeats 4600000


variable {p : Plan} {heap : List Alloc} {M N : Mem} {x : State p.Id} {s z : Thread}
  {u : p.Id} {a : Round p} {i j k n : ℕ} {r : Round.Result} {tape : WordTape} {l : Loc}
  {R W : WriteSet}


namespace Plan

def exitPoint := point 2684 []

theorem exit (u : p.Id) (hs : Scalar.Live s exitPoint) :
    Maximum.Path (p.prog heap) u p.status R M N (Maximum.halt (p.prog heap) u) s blank 0 := by
  have pc : s.pc = 2684 := hs.pc
  exact .plain (Lane.exit hs.safe (by rw [pc]; rfl)) ⟨rfl,hs.safe⟩

def leader := point 2665 []
def update (p : Plan) := point 2683 [(2430,p.draw+p.s.drawStatus)]

theorem locateStatus (h : p.s.Valid) (a : Parameters p ((p.prog heap).env u) (p.prog heap).init)
    (lt : p.draw+p.s.drawStatus < 2^64) :
    let P := p.prog heap
    Through P u Word.Param blank P.init leader P.init p.update := by
  have allow : ∀ l, Word.Param l → Word.Param l := fun _ => id
  refine through (C:=white_kernel.body)
    (path:=.block 18 [.load p.draw,.vector [p.s.width,p.s.dim],.load p.s.n,
      .vector [p.s.count,p.s.digits]] .stop) rfl ?_
  exact path%[Word.load_param a.draw allow [],2,rfl,Word.vector_param a.dimensions allow [],
    1,Word.load_param a.n allow [],1,rfl,Word.vector_param a.shape allow [],10,rfl,rfl,
    congrArg some (Digits.flag_eq h lt),True.intro]

theorem raiseFlag (f : Input p heap tape M) (u : p.Id) (hs : Scalar.Live s leader)
    (allow : ∀ l, Word.Param l → R l) :
    Maximum.Path (p.prog heap) u p.status R M N (Maximum.halt (p.prog heap) u) s blank 1 := by
  obtain ⟨addr,lt⟩ := f.regions.target f.placed f.adm u
  have a := arguments f.valid f.placed f.regions u
  obtain ⟨y,run,hy⟩ := (locateStatus f.valid a lt).receive hs N
  have lane : Lane (p.prog heap) u Word.Param M N s y blank :=
    run.toSpec rfl rfl (fun l h => (f.args l h).symm) (fun _ _ => rfl)
  refine .before (lane.read allow) ?_
  have pc : y.pc = 2683 := hy.pc
  have ptr : y.val ((p.prog heap).env u) (.disp 2430 64 0) =
      some (p.draw+p.s.drawStatus) := hy.src (congrArg some (disp_eq lt))
  refine Maximum.Path.update (a:=1) (v:=0) (sp:=.generic) (dest:=2431)
    (src:=.imm 1) hy.safe (by rw [pc]; rfl) ptr rfl (by decide : (1:ℕ) < 2^32) addr ?_
  intro old
  exact exit u ⟨congrArg (·+1) pc,hy.safe,by intro r n h; contradiction⟩

end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
