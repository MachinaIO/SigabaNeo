import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetAccess
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetImage

/-! # The complete eight-lane execution, including the grid boundary -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Octet

set_option maxRecDepth 57000
set_option maxHeartbeats 7800000


namespace Plan
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}

variable {d : Data} {Y : Mem}

theorem finish (a : Input p heap d) (hk : k < p.s.n) (lt : k < p.blocks*8)
    (out : p.published Y k (p.digitsOf d k) d.proposal) :
    Finish (task a.source.valid heap d Y lt) (p.prog heap).init
      (d.target (p.slot k)) (p.row d k) := by
  classical
  intro M same data
  let g := task a.source.valid heap d Y lt
  let N : Mem := fun l => if p.selected k l then Y l else M l
  have change : Change g M N (p.assigned k) := by
    refine ⟨fun _ _ _ => Or.inr,?_⟩
    rw [assigned_eq lt]
    exact fun _ h => (ite_eq_right h).symm
  refine Complete.finish change ?_ ?_
  · intro t s ht hs
    change Live s (p.finalSite k (d.target (p.slot k)) (p.row d k) (lane t)) at hs
    change Maximum.Run (p.prog heap) (· = t) 0 p.status (p.flag d) (p.result d)
      (p.readable k t) (p.assigned k t) ⟨fun _ => s,M⟩ N
    by_cases lead : lane t = 0
    · rw [lead] at hs
      have rw : p.assigned k t = p.regionOf k := by
        funext l;simp only [assigned,selected,lead,hk,true_and]
      rw [rw]
      have incl (l : Loc) (v : p.reading k l) : p.readable k t l :=
        v.imp_right fun w => .inr ⟨lead,hk,columns_sub w⟩
      exact (leaderExit a hk ht lead same incl (apart_readable a.source.valid ht) out data hs).change
        (.refl _) (fun _ w => (ite_eq_left (show p.selected k _ from ⟨hk,w⟩)).symm)
    · have rw : p.assigned k t = blank := by funext l;simp only [assigned,lead,false_and,blank]
      rw [rw]
      apply inactiveExit t lead hs
      rw [result,ite_eq_right (fun e => lead e.2)]
  rw [assigned_eq lt]
  exact fun _ w => ⟨w,ite_eq_left w⟩

theorem padded (a : Input p heap d) (lt : k < p.blocks*8) (out : p.s.n ≤ k) (Y : Mem) :
    Complete (task a.source.valid heap d Y lt) (p.prog heap).init
      (fun t s => s = ((p.prog heap).env t).start) := by
  have h := a.source.valid
  let P := p.prog heap
  let g := task h heap d Y lt
  refine Complete.finish (Change.none g P.init) ?_
    (fun _ e => False.elim ((not_lt.mpr out) e.1))
  intro t s ht e
  subst s
  have hu : members k t := ht
  have read : ∀ l, Word.Param l → g.read t l := fun _ v => .inl (.inl v)
  have first := boot (W:=blank) h hu read
    (arguments h a.source.placed a.source.regions t)
  have last := outside (heap:=heap) (R:=g.read t) (W:=blank) h hu out
  obtain ⟨b,l,hb⟩ := first.receive (.refl rfl) P.init
  obtain ⟨c,m,hc⟩ := last.receive hb P.init
  obtain ⟨z,r,hz⟩ := exit (p:=p) (heap:=heap) (u:=t) (M:=P.init) (N:=P.init) hc
  have zero : p.result d t = 0 := by rw [result,ht,ite_eq_right (fun e => (not_lt.mpr out) e.1)]
  exact Maximum.Run.singleLane ((l.before m).pureEnd r) hz (fun _ e => e.elim) zero

def launchState (p : Plan) (heap : List Alloc) (t : p.Id) (s : Thread) :=
  s = ((p.prog heap).env t).start

theorem complete (a : Input p heap d) (lt : k < p.blocks*8) :
    let P := p.prog heap
    let Y := p.image d P.init
    Complete (task a.source.valid heap d Y lt) P.init (p.launchState heap) := by
  have h := a.source.valid
  let P := p.prog heap
  let Y := p.image d P.init
  by_cases hk : k < p.s.n
  · have hi := h.slot_lt hk
    exact startAt (access h heap d Y hk lt) a.source hk
      (a.target _ hi) (a.ap _ hi) a.flag (finish a hk lt (output h hk d P.init))
  exact padded a lt (not_lt.mp hk) Y

theorem octetRun (a : Input p heap d) (lt : k < p.blocks*8) :
    let P := p.prog heap
    let Y := p.image d P.init
    ∃ U : WriteSet, (∀ l, U l → p.workspace k l) ∧ ∃ N : Mem,
      (∀ l, ¬U l → Y l = N l) ∧
      Maximum.Run P (members k) 1 p.status (p.flag d) (p.result d) (p.reads k)
        (fun l => p.selected k l ∨ U l) (Block.initial P) N := by
  classical
  let P := p.prog heap
  let Y := p.image d P.init
  obtain ⟨W,Z,sub,values,_,go⟩ := (complete a lt).run (Block.initial P).thread (fun _ _ => rfl)
  let U (l : Loc) := W l ∧ p.workspace k l
  let N : Mem := fun l => if U l then Z l else Y l
  have eq : W = (fun l => p.selected k l ∨ U l) := by
    funext l
    refine propext ⟨fun w => ?_,fun e => e.elim (fun v => (values _ v).1) And.left⟩
    obtain ⟨t,ht,b⟩ := sub l w
    exact (owner (p:=p) ht b).imp_right (fun h => ⟨w,h⟩)
  refine ⟨U,fun _ => And.right,N,fun _ h => (ite_eq_right h).symm,?_⟩
  have same (l : Loc) (h : W l) : Z l = N l := by
    by_cases e : U l
    · exact (ite_eq_left e).symm
    have r := (show p.selected k l ∨ U l from congrFun eq l ▸ h).resolve_right e
    exact (values _ r).2.trans (ite_eq_right e).symm
  rw [← eq]
  exact go.change (.refl _) same

end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
