import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionExit

/-! # Composing the leader's private and public writes -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape PtxSym.Block.Choice

set_option maxRecDepth 40960
set_option maxHeartbeats 7200000


namespace Plan


abbrev lead : Id := (zero,0)

def own (p : Plan) (l : Loc) := (∃ i, l = .heap 3 i) ∨ Depot.whole p.mode.frameSpace lead l
def readSet (p : Plan) (l : Loc) := stable l ∨ Depot.whole p.mode.frameSpace lead l

/-- The leader owns the proposal and its private words. Other lanes only
read the proposal during the reduction, before the last barrier. -/
def Post (p : Plan) (heap : List Alloc) (M F : Mem) (v : Thread) :=
  ∃ N, (∀ l, ¬Depot.Private l → N l = F l) ∧ ∀ s, Scalar.Live s v →
    Single (p.prog heap) lead p.readSet M N s (finished (p.prog heap) lead) p.own

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


variable {v z : Thread} {F : Mem}

theorem param (p : Plan) : ∀ l, Word.Param l → p.readSet l := fun _ h => .inl (.inl h)

theorem read_own (l : Loc) (h : p.own l) : p.readSet l := by
  rcases h with ⟨_,rfl⟩ | h
  · exact .inl (.inr ⟨_,_,rfl⟩)
  · exact .inr h

theorem private_stable (h : Depot.Private l) : ¬stable l := by
  rintro (⟨a,b,e⟩|⟨k,i,e⟩)
  · exact h.param _ _ e
  · exact h.alloc _ _ e

theorem own_area (l : Loc) (h : p.own l) : ¬area 0 l := by
  rintro ⟨_,e⟩
  obtain ⟨i,_,rfl⟩ := owns e
  rcases h with ⟨_,bad⟩|a
  · cases bad
  · exact (Depot.region.private a).shared _ _ _ rfl

theorem Post.pre (h : p.Post heap N F z)
    (go : Moves (p.prog heap) lead p.readSet W M N v z)
    (sub : ∀ l, W l → p.own l)
    (same : ∀ l, p.readSet l → ¬W l → M l = N l) :
    p.Post heap M F v := by
  obtain ⟨Y,vis,tail⟩ := h
  refine ⟨Y,vis,?_⟩
  intro s hs
  obtain ⟨u,q,hu⟩ := go _ hs
  have eq : (fun l => W l ∨ p.own l) = p.own := by
    funext l
    exact propext ⟨fun a => a.elim (sub _) id,Or.inr⟩
  have result := Single.seq q (tail _ hu) same (fun l a b => (b (sub l a)).elim)
  rwa [eq] at result

theorem Post.before (h : p.Post heap M F z)
    (go : Through (p.prog heap) lead R blank M v M z)
    (inputs : ∀ l, R l → p.readSet l) : p.Post heap M F v := by
  obtain ⟨Y,vis,tail⟩ := h
  refine ⟨Y,vis,?_⟩
  intro s hs
  obtain ⟨u,q,hu⟩ := go.receive hs M
  exact Single.before (q.read inputs) (tail _ hu)

theorem Post.choose (h : p.Post heap M F z)
    (go : ∀ s, Scalar.Live s v →
      Choice.Path (p.prog heap) lead p.readSet M M (fun u => Scalar.Live u z) s blank) :
    p.Post heap M F v := by
  obtain ⟨Y,vis,tail⟩ := h
  exact ⟨Y,vis,fun s hs => (go s hs).resume tail⟩

def haltPoint (m : Mode) := point (m.atSite 1275 4799) []

theorem stop (p : Plan) (heap : List Alloc) (t : Id) (R : WriteSet) (M N : Mem)
    {s : Thread} (hs : Scalar.Live s (haltPoint p.mode)) :
    ∃ z, Lane (p.prog heap) t R M N s z blank ∧ finished (p.prog heap) t z := by
  have pc : s.pc = p.mode.atSite 1275 4799 := hs.pc
  have e : ((p.prog heap).env t).code[s.pc]? = some (none,.exit) := by
    rw [pc,(p.device heap).code]
    cases p.mode <;> rfl
  exact ⟨_,Lane.exit hs.safe e,rfl,hs.safe⟩

theorem issue (go : Moves (p.prog heap) lead p.readSet W M N v (haltPoint p.mode))
    (sub : ∀ l, W l → p.own l)
    (same : ∀ l, p.own l → ¬W l → M l = N l)
    (vis : ∀ l, ¬Depot.Private l → N l = F l) :
    p.Post heap M F v := by
  refine ⟨N,vis,?_⟩
  intro s hs
  obtain ⟨z,r,hz⟩ := go _ hs
  obtain ⟨u,q,endStep⟩ := stop p heap lead blank M N hz
  have last := r.pureEnd q
  exact Single.plain (Block.Spec.keep last sub read_own same) endStep

end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
