import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDraw
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStore

/-! # One complete stage, including memory changes before the next ballot -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plan Octet

set_option maxRecDepth 58000
set_option maxHeartbeats 6900000

variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


namespace Octet
variable {g : Goal p k}

/-- The leader owns the stored digits. Every lane owns its exact-test scratch. -/
structure Access (g : Goal p k) : Prop extends Allows g where
  columns : ∀ j < p.digits, ∀ t, coeff t = k → ∀ l, p.made k j t l → g.own t l

theorem Complete.read {v w : ℕ → Thread} (tail : Complete g M (Octet.At p w))
    (access : Allows g) (step : ∀ t : p.Id, Through (p.prog g.heap) t p.common blank M
      (v (lane t)) M (w (lane t))) :
    Complete g M (Octet.At p v) := by
  apply tail.plain
  intro t s ht hs
  obtain ⟨z,l,hz⟩ := (step t).receive hs M
  exact ⟨z,l.read (fun l h => access.read _ ht l (.inl h)),hz⟩

end Octet

namespace Plan

def stable (p : Plan) (M N : Mem) := ∀ l, p.common l → M l = N l

theorem stable.refl (p : Plan) (M : Mem) : p.stable M M := fun _ _ => rfl

theorem stable.trans {L : Mem} (a : p.stable M N) (b : p.stable N L) :
    p.stable M L := fun l h => (a _ h).trans (b _ h)

theorem stable.put (p : Plan) (M : Mem) (k j x : ℕ) : p.stable M (p.put M k j x) :=
  fun l h => Word.frame l (fun w => Plan.apart w h)

theorem stable.scratch (e : ∀ l, ¬p.workspace k l → M l = N l) : p.stable M N :=
  fun l h => e l (fun w => work_free (workspace_private w) h)

def failed (p : Plan) (k i : ℕ) := p.returnPoint k i 0 1
def success (p : Plan) (k i : ℕ) := p.returnPoint k i 0 0

end Plan

namespace Stage
variable {g : Goal p b.row} {d : Digit} {v : ℕ → ℕ}

theorem Valid.advance (h : b.Valid) (access : Access g) (f : Source p g.heap tape M)
    (record : b.Recorded M v) (hd : d.value < 2^64)
    (ok : b.allowed d.value)
    (tail : ∀ N, p.stable M N → (b.next d.value).Recorded N (b.save d.value v) →
      Complete g N (Octet.At p (b.resume d.value d.pos))) :
    Complete g M (Octet.At p (fun i => b.sampled i (some d))) := by
  have hc (t : p.Id) : Screen.At .gadget (p.prog g.heap) t := rfl
  suffices Complete g M (Octet.At p (b.extracted b.route d)) from
    this.pure fun t => h.extracted (hc t) ok (lane t)
  by_cases lift : b.i = p.extras
  · rw [route,ite_eq_right (not_lt.mpr lift.le),ite_eq_left lift]
    have run := tail M (.refl _ _) (record.same h lift d.value)
    exact run.pure fun t =>
      (h.lifting (hc t) lift hd _).chain (h.resume (hc t) _ _ _)
  have run := tail _ (.put _ _ _ _ _) (record.put h lift hd)
  have ordinary : Complete g (p.put M b.row b.place d.value)
      (Octet.At p (b.extracted b.afterStore d)) :=
    run.pure fun t => h.update (hc t) lift hd _
  refine ordinary.before (put_change (access.columns _ (h.place_lt lift)) M d.value) ?_
  intro t s _ hs
  obtain ⟨z,path,hz⟩ := h.store f t lift hd s hs
  exact ⟨z,path.read (fun _ e => e.elim),hz⟩

end Stage

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
