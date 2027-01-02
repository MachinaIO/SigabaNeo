import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteCells
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteSolve

/-! # Isolation of scratch frames, output words and the failure flag -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Warp64 Ballot

set_option maxRecDepth 24576
set_option maxHeartbeats 3800000


variable {p : Plan} {heap : List Alloc} {M N : Mem} {x : State p.Id} {s z : Thread}
  {u : p.Id} {a : Round p} {i j k n : ℕ} {r : Round.Result} {tape : WordTape} {l : Loc}
  {R W : WriteSet}


namespace Plan

def workspace (p : Plan) (k : ℕ) (l : Loc) := ∃ u : p.Id, members k u ∧ localFrame u l
def reads (p : Plan) (k : ℕ) (l : Loc) := p.common l ∨ p.workspace k l

theorem workOwners (p : Plan) (k : ℕ) :
    Owners (members k) (p.workspace k) (fun u : p.Id => localFrame u) :=
  ⟨fun _ => Iff.rfl,fun _ _ _ _ _ => Depot.whole.thread⟩

theorem workspace_private (h : p.workspace k l) : Depot.Private l := by
  obtain ⟨_,_,m⟩ := h
  exact Depot.region.private m

theorem work_free (h : Depot.Private l) : ¬p.common l := by
  rintro (⟨name,j,e⟩|⟨j,_,e⟩)
  · exact h.param name j e
  · exact h.alloc _ _ e

theorem work_clear (h : p.workspace k l) : ¬p.status.owns l := by
  intro a
  obtain ⟨_,_,e⟩ := (Word.target_owns _).mp a
  exact (workspace_private h).alloc _ _ e

theorem work_separated (h : p.workspace k l) (c : p.workspace j l) : k = j := by
  obtain ⟨t,a,r⟩ := h
  obtain ⟨u,b,s⟩ := c
  obtain rfl := Depot.whole.thread r s
  exact a.symm.trans b

theorem work_cell (h : p.workspace k l) (c : cell i l) : False := by
  obtain ⟨_,_,e⟩ := c
  exact (workspace_private h).alloc _ _ e

theorem remaining_read (h : p.remaining k i l) : ¬p.reads j l := by
  rintro (m|m)
  · exact remaining_free h m
  obtain ⟨_,_,_,c⟩ := h
  exact work_cell m c

theorem status_read (h : p.status.owns l) : ¬p.reads k l := by
  rintro (m|m)
  · obtain ⟨_,_,rfl⟩ := (Word.target_owns _).mp h
    rcases m with ⟨_,_,e⟩|⟨_,_,e⟩ <;> simp at e
  · exact work_clear m h

theorem Filled.carry (out : p.Filled M k i r) (eq : ∀ l, ¬p.workspace j l → M l = N l) :
    p.Filled N k i r := by
  intro u lo hi
  exact (out _ lo hi).agree (fun l c => eq l (fun m => work_cell m c))

end Plan

theorem Input.carry (f : Input p heap tape M) (eq : ∀ l, ¬p.workspace j l → M l = N l) :
    Input p heap tape N := by
  have same (l) (h : p.common l) : M l = N l :=
    eq l (fun m => Plan.work_free (Plan.workspace_private m) h)
  refine ⟨f.valid,f.placed,f.regions,f.adm,fun l h => (f.args l h).trans
    (same l (.inl h)),?_⟩
  intro i hi
  apply (f.words i hi).agree
  rintro l ⟨k,lt,rfl⟩
  exact same _ (.inr ⟨8*i+k,by omega,by simp⟩)


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
