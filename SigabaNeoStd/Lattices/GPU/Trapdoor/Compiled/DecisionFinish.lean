import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionJudge

/-! # Returning the public decision image for all CTA schedules -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape PtxSym.Block.Choice

set_option maxRecDepth 40960
set_option maxHeartbeats 7000000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


variable {n : ℕ} {F : Mem}

def Result (p : Plan) (heap : List Alloc) (n : ℕ) (F : Mem) :=
  ∃ M, (∀ l, ¬Depot.Private l → M l = F l) ∧
    Total (p.prog heap) n (fun y => Ended (p.prog heap) y ∧ y.mem = M)
      (initial (p.prog heap))

theorem shared_outside (h : ¬area 0 l) : p.shared d M l = M l := by
  apply installed_frame
  rintro ⟨i,e⟩
  rw [Subsingleton.elim i zero] at e
  exact h e

theorem load_same (p : Plan) (d : Data) (M : Mem) (l : Loc) (h : p.readSet l) :
    p.shared d M l = M l := by
  rcases h with h|h
  · exact fixed _ _ _ h
  · exact shared_outside (own_area (p:=p) _ (.inr h))

theorem shared_same (p : Plan) (d : Data) (h : M l = N l) :
    p.shared d M l = p.shared d N l := by
  cases l <;> try exact h
  case byte name home i =>
    rcases home with _|⟨c,_|t⟩ <;> try exact h
    simp only [shared,snapshot,install,h]

theorem visibleShared (eq : ∀ l, ¬Depot.Private l → N l = F l) (p : Plan) (d : Data)
    (l : Loc) (h : ¬Depot.Private l) : p.shared d N l = p.shared d F l :=
  shared_same p d (eq l h)

theorem Link.last (b : Link p heap d) (key : p.mode = .first → d.keyFlag = 0)
    (tail : ∀ z, Scalar.Live z (p.next d) → Single (p.prog heap) lead p.readSet
      (p.prog heap).init N z (finished (p.prog heap) lead) p.own)
    (t : Id) (z : Thread) (hz : after p.context p.s d.parts (p.seed d) (p.count-1) t z) :
    let P := p.prog heap
    Final P t (p.shared d P.init) (p.shared d N) z p.own := by
  let P := p.prog heap
  let M := p.shared d P.init
  have pos := p.count_pos
  have lt : p.count-1 < p.context.count := by change _ < p.count;omega
  obtain ⟨u,r,hu⟩ := (b.source key).next lt hz P.init P.init (fun _ _ => rfl)
  rw [Nat.sub_add_cancel pos,ite_eq_right (show ¬p.count < p.context.count from Nat.lt_irrefl _)] at hu
  by_cases zero : t.2.val = 0
  · have et : t = lead := Prod.ext (Subsingleton.elim _ _) (Fin.ext zero)
    subst t
    obtain ⟨s,q,hs⟩ := b.judge.receive hu P.init
    have pre : Lane P lead p.readSet P.init P.init z s blank :=
      (Lane.before (R:=stable) r q).read (fun _ => Or.inl)
    have run := Single.before pre (tail _ hs)
    have go : Single P lead p.readSet M (p.shared d N) z (finished P lead) p.own :=
      run.change ⟨fun _ _ => rfl,fun l h => (load_same p d P.init l h).symm⟩
        (fun l h => (load_same p d N l (read_own _ h)).symm)
    exact go.inputs (S:=allBytes) (fun _ _ => trivial)
  · obtain ⟨v,q,done⟩ := other (M:=P.init) (N:=P.init) p heap t zero (p.total d) hu
    rw [leader,ite_eq_right zero] at r
    have go : Lane P t blank M (p.shared d N) z v blank :=
      (r.before q).toSpec rfl rfl (fun _ h => h.elim) (fun _ h => h.elim)
    simp only [Final,leader,ite_eq_right zero]
    exact Single.plain go done

theorem writable_own (p : Plan) (heap : List Alloc) (ok : isWritableAllocIdx n 3 = true)
    (l : Loc) (hl : p.own l) : writable (p.prog heap) n l := by
  rcases hl with ⟨_,rfl⟩|⟨_,_,_,_,rfl⟩
  · exact ok
  · rcases p with ⟨m,_,_,_⟩
    cases m <;> rfl

theorem Link.reduce (b : Link p heap d) (key : p.mode = .first → d.keyFlag = 0)
    (ok : isWritableAllocIdx n 3 = true) (post : p.Post heap (p.prog heap).init F (p.next d))
    (frame : ∀ l, ¬p.own l → F l = (p.prog heap).init l) :
    p.Result heap n (p.shared d F) := by
  let P := p.prog heap
  have pos := p.count_pos
  have lt : p.count-1 < p.context.count := by change _ < p.count; omega
  obtain ⟨f,r,ready⟩ := (b.source key).reduce lt
  obtain ⟨Y,eq,tail⟩ := post
  have result := lastBlock (p.device heap) ready (b.last key tail) own_area
  have after : Choice.Run P (blockOf zero) 2 allBytes
      (fun l => area 0 l ∨ p.own l) (initial P) (p.shared d Y) (finished P) := by
    refine Choice.Run.before (r.inputs (fun _ _ => trivial)) result ?_ ?_
    · intro l _ miss
      exact (shared_outside (p:=p) (d:=d) (M:=P.init) miss).symm
    · intro l h miss
      have vis : ¬Depot.Private l := by
        obtain ⟨_,e⟩ := h
        obtain ⟨_,_,rfl⟩ := owns e
        exact fun bad => bad.shared _ _ _ rfl
      rw [visibleShared eq p d l vis]
      exact shared_same p d (frame l miss).symm
  refine complete after ?_ (visibleShared eq p d) ?_
  · rintro l (⟨w,h⟩|h)
    · obtain ⟨_,_,rfl⟩ := owns h
      rcases p with ⟨m,_,_,_⟩
      cases m <;> rfl
    · exact writable_own p heap ok _ h
  · intro l miss
    rw [shared_outside (not_or.mp miss).1,frame _ (not_or.mp miss).2]

end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
