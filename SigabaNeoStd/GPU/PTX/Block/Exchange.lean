import SigabaNeoStd.GPU.PTX.Block.Join

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! Simultaneous register exchanges on a physical warp or one octet. Every lane reads its
operand before any destination register changes. -/

variable {T : Type} {P : Machine T} {x y : State T} {t : T}
  {o o' : Offers} {span : Span} {g : T → Prop}

theorem collected.unique (a : collected P x t span o) (b : collected P x t span o') : o = o' := by
  funext k
  by_cases hk : span.includes (P.env t).lane k
  case neg => exact (a.2.1 k hk).trans (b.2.1 k hk).symm
  obtain ⟨u,hu,rfl⟩ := a.1 k hk
  obtain ⟨z,hz,eq⟩ := a.2.2 u hu
  obtain ⟨z',hz',eq'⟩ := b.2.2 u hu
  rw [eq,eq',Option.some.inj (hz.symm.trans hz')]

structure Cover (P : Machine T) (g : T → Prop) (span : Span) : Prop where
  member : ∃ t, g t
  members : ∀ t, g t → ∀ u, part P (.exchange span) t u ↔ g u
  lanes : ∀ t, g t → ∀ k, span.includes (P.env t).lane k → ∃ u, g u ∧ (P.env u).lane = k

structure Exchange (span : Span) (e : Env Reg Loc) (s : Thread) (o : Offers) (z : Thread) : Prop where
  safe : s.fault = false
  site : reached e s (.exchange span)
  absent : ∀ k, ¬span.includes e.lane k → o k = none
  send : ∃ a, offered e s = some a ∧ o e.lane = some a
  receive : exchangeStep span e s o = some z

theorem exchange (cover : Cover P g span)
    (ready : ∀ t, g t → Exchange span (P.env t) (x.thread t) o (y.thread t)) :
    Spec P g 1 (fun _ => False) (fun _ => False) x y := by
  classical
  refine ⟨1, fun v hv u hu => ?_⟩
  have before := hv.trans (Agreement.restrict hu (fun _ => id) (fun _ h => h.elim))
  have current (t : T) (ht : g t) : Exchange span (P.env t) (u.thread t) o (y.thread t) := by
    rw [← before.threads t ht]
    exact ready t ht
  have offers (t : T) (ht : g t) : collected P u t span o := by
    constructor
    · intro k hk
      obtain ⟨i,hi,eq⟩ := cover.lanes t ht k hk
      exact ⟨i,(cover.members _ ht _).mpr hi,eq⟩
    · exact ⟨(current t ht).absent,fun i hi => (current i ((cover.members _ ht _).mp hi)).send⟩
  constructor
  · obtain ⟨t,ht⟩ := cover.member
    let w : State T := ⟨fun i => if g i then y.thread i else u.thread i, u.mem⟩
    refine ⟨(t,.meet (.exchange span)),w,⟨ht,le_rfl⟩,rfl,?_,?_⟩
    · intro i hi
      have h := (cover.members _ ht _).mp hi
      have e := current i h
      refine ⟨e.safe,e.site,?_⟩
      rw [resumeAt,show w.thread i = y.thread i from ite_eq_left h]
      exact ⟨o,offers i h,e.receive⟩
    · exact fun i hi => ite_eq_right (mt (cover.members _ ht _).mpr hi)
  · rintro ⟨t,a⟩ z ⟨ht,_⟩ hz
    have eq := Next.rank (t := t) (a := a) (P := P) (x := u) (y := z) hz (current t ht).site
    subst a
    refine ⟨⟨⟨fun i hi => (hz.2.2 i (mt (cover.members _ ht _).mp hi)).symm,
      fun _ _ => congrFun hz.1.symm _⟩, trivial⟩, ?_⟩
    intro w hw
    refine ⟨fun i hi => ?_,fun _ hfalse => hfalse.elim⟩
    have e := (hz.2.1 _ ((cover.members _ ht _).mpr hi)).2.2
    rw [resumeAt] at e
    obtain ⟨o',ho',out⟩ := e
    rw [ho'.unique (offers _ hi)] at out
    exact (Option.some.inj ((current _ hi).receive.symm.trans out)).trans (hw.threads _ hi)

end PtxSym.Block
