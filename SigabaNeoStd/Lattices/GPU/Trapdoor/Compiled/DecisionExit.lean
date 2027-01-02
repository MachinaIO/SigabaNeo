import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionBoot
import SigabaNeoStd.GPU.PTX.Block.ChoiceWarps
import SigabaNeoStd.GPU.PTX.Block.Finite
import SigabaNeoStd.GPU.PTX.Block.MaximumMemory

/-! # Completing the warp that runs the refinement comparison -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape PtxSym.Block.Choice

set_option maxRecDepth 32768
set_option maxHeartbeats 7000000


variable {P : Machine Id} {C : List PInstr} {N : Mem} {U : WriteSet}
    {x : State Id} {post : Id → Thread → Prop}

abbrev allBytes : WriteSet := fun _ => True

abbrev Final (P : Machine Id) (t : Id) (M N : Mem) (s : Thread) (U : WriteSet) :=
  Choice.Single P t (leader allBytes t) M N s (finished P t) (leader U t)

theorem lastWarp (dev : Device P C)
    (ready : Pass.Ready P zero x (area 0) post)
    (tail : ∀ t z, post t z → Final P t x.mem N z U) (w : Fin 8) :
    Choice.Run P (warpOf zero w) 1 (fun l => area 0 l ∨ assigned (leader allBytes) zero w l)
      (assigned (leader U) zero w) x N (finished P) := by
  obtain ⟨f,r,hs⟩ := ready w
  let R := fun l => area 0 l ∨ assigned (leader allBytes) zero w l
  have endRun : Choice.Run P (warpOf zero w) 1 R (assigned (leader U) zero w)
      ⟨f,x.mem⟩ N (finished P) := by
    refine Choice.Run.warpLanes dev.geom (leader allBytes) (leader U)
      (fun t ht _ h => .inr ⟨t,ht,h⟩) (fun _ => Iff.rfl) ?_ ?_ (fun _ _ _ h => .inl h.1)
    · intro t u ht hu l e b
      have first := (only_leader e).1
      have second := b.elim (fun k => (only_leader k).1) (fun k => (only_leader k).1)
      exact Prod.ext (ht.1.trans hu.1.symm) (Fin.ext (first.trans second.symm))
    · intro t ht
      obtain ⟨s,p,h⟩ := hs _ ht
      have lane : Lane P t (leader allBytes t) x.mem x.mem (f t) s blank :=
        p.read (fun _ a => a.elim)
      exact Choice.Single.group (Choice.Single.before lane (tail _ _ h)) rfl (fun _ _ => rfl)
  simpa only [blank,false_or] using!
    Choice.Run.before (r.inputs (S:=R) (fun _ => Or.inl)) endRun
      (fun _ _ _ => rfl) (fun _ h => h.elim)

theorem lastBlock (dev : Device P C)
    (ready : Pass.Ready P zero x (area 0) post)
    (tail : ∀ t z, post t z → Final P t x.mem N z U)
    (diff : ∀ l, U l → ¬area 0 l) :
    Choice.Run P (blockOf zero) 2 allBytes U x N (finished P) := by
  refine Choice.Run.blockWarps dev.geom
    (fun i l => area 0 l ∨ assigned (leader allBytes) zero i l)
    (assigned (leader U) zero) (fun _ _ _ => trivial)
    ?_ ?_ (lastWarp dev ready tail) (fun _ _ _ h => .inl h.1)
  · intro l
    refine ⟨fun a => ⟨0,(zero,0),⟨rfl,rfl⟩,?_⟩,fun ⟨_,_,_,k⟩ => (only_leader k).2⟩
    exact a
  · rintro i j l ⟨t,ht,a⟩ ((b|⟨u,hu,b⟩)|⟨u,hu,b⟩)
    · exact (diff l (only_leader a).2 b).elim
    all_goals
      have k := (only_leader a).1.trans (only_leader b).1.symm
      exact Fin.ext (ht.2.symm.trans ((congrArg (· / 32) k).trans hu.2))

theorem allThreads : blockOf zero = fun _ => True := by
  funext t
  exact propext ⟨fun _ => trivial,fun _ => Subsingleton.elim _ _⟩

theorem complete {n : ℕ} {F : Mem}
    (go : Choice.Run P (blockOf zero) 2 allBytes U (initial P) N (finished P))
    (ok : ∀ l, U l → writable P n l)
    (visible : ∀ l, ¬Depot.Private l → N l = F l)
    (frame : ∀ l, ¬U l → F l = P.init l) :
    ∃ M, (∀ l, ¬Depot.Private l → M l = F l) ∧
      Total P n (fun y => Ended P y ∧ y.mem = M) (initial P) := by
  classical
  rw [allThreads] at go
  obtain ⟨_,steps⟩ := go.finish (fun _ _ => id)
  let M := fun l => if U l then N l else P.init l
  refine ⟨M,?_,(steps.total ok).mono ?_⟩
  · intro l h
    unfold M
    split
    · exact visible l h
    · exact (frame l (by assumption)).symm
  · rintro z ⟨halt,stored,other⟩
    refine ⟨halt,funext fun l => ?_⟩
    unfold M
    split
    · exact stored _ (by assumption)
    · exact other _ (by assumption)


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
