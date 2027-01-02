import SigabaNeoStd.GPU.PTX.Block.Preserve
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetCollect
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetOctetExit

/-! # Local scratch frames and persistent launch inputs -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plan Octet

set_option maxRecDepth 32768
set_option maxHeartbeats 5200000

variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


namespace Plan

def workspace (p : Plan) (k : ℕ) := region k (scratch (p:=p))

theorem workOwners (p : Plan) (k : ℕ) :
    Owners (members k) (p.workspace k) (scratch (p:=p)) :=
  ⟨fun _ => Iff.rfl,fun _ _ _ _ _ => Depot.whole.thread⟩

theorem workspace_private (h : p.workspace k l) : Depot.Private l := by
  obtain ⟨_,_,m⟩ := h
  exact Depot.region.private m

theorem work_free (h : Depot.Private l) : ¬p.common l := by
  rintro (⟨name,j,e⟩|⟨j,_,e⟩|⟨j,e⟩|⟨j,e⟩)
  · exact h.param name j e
  all_goals exact h.alloc _ _ e

theorem work_clear (h : p.workspace k l) : ¬p.status.owns l := by
  intro a
  obtain ⟨_,_,e⟩ := (Word.target_owns _).mp a
  exact (workspace_private h).alloc _ _ e

theorem work_separated (h : p.workspace k l) (c : p.workspace j l) : k = j := by
  obtain ⟨t,a,r⟩ := h
  obtain ⟨u,b,s⟩ := c
  obtain rfl := Depot.whole.thread r s
  exact a.symm.trans b

end Plan

theorem Source.update (f : Source p heap tape M) (same : ∀ l, p.common l → M l = N l) :
    Source p heap tape N := by
  refine ⟨f.valid,f.placed,f.regions,f.adm,fun l h => (f.args l h).trans
    (same l (.inl h)),?_⟩
  intro i hi
  apply (f.words i hi).agree
  rintro l ⟨j,lt,rfl⟩
  exact same _ (.inr (.inr (.inl ⟨_,rfl⟩)))

theorem Source.carry (f : Source p heap tape M) (eq : ∀ l, ¬p.workspace k l → M l = N l) :
    Source p heap tape N :=
  f.update fun l h => eq l (fun m => Plan.work_free (Plan.workspace_private m) h)

namespace Octet

structure Allows (g : Goal p k) : Prop where
  read : ∀ t, coeff t = k → ∀ l, readLane t l → g.read t l
  own : ∀ t, coeff t = k → ∀ l, scratch t l → g.own t l

def At (p : Plan) (site : ℕ → Thread) (t : p.Id) (s : Thread) :=
  Live s (site (lane t))

theorem Complete.pure {g : Goal p k} {v w : ℕ → Thread} (tail : Complete g M (At p w))
    (step : ∀ t : p.Id, Through (p.prog g.heap) t blank blank M (v (lane t)) M
      (w (lane t))) :
    Complete g M (At p v) := by
  apply tail.plain
  intro t s _ h
  obtain ⟨z,l,hz⟩ := (step t).receive h M
  exact ⟨z,l.read (fun _ e => e.elim),hz⟩

end Octet

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
