import SigabaNeoHardware.PTX

/-!
# Return-only kernels

Each thread can stop before its first instruction or issue one exit. The only other
events are the initial writes, one per location. The witness uses disjoint names for
these two classes of events. Safety and readback apply to arbitrary event names.
-/
namespace SigabaNeo.Hardware.PTX.Return
open Lachesis Lachesis.Front Lachesis.Exec
set_option maxHeartbeats 2000000

variable {T E : Type} (P : Prog T Nat Nat Loc Reg)
  (G : Exec (ids T Nat Nat Loc) E)

def recExit : StepOut Loc := ⟨[[.exit]], []⟩
def doneState (e : Env Reg Loc) := { e.start with pc := e.code.length }
def Starts (e : Env Reg Loc) := e.code[e.start.pc]? = some (none, .exit)

theorem firstStep {e : Env Reg Loc} (h : Starts e) (r s) :
    Valid e e.start r s ↔ (recExit, doneState e) = (r,s) := by
  unfold Valid
  rw [h]
  change (∃ _ : Unit, some (recExit, doneState e) = some (r,s)) ↔ _
  simp

theorem prefixRun {e : Env Reg Loc} (h : Starts e) {rs s} (hr : Run e e.start rs s) :
    (rs = [] ∧ s = e.start) ∨ (rs = [recExit] ∧ s = doneState e) := by
  cases rs with
  | nil => exact .inl ⟨rfl, hr⟩
  | cons r rs =>
    obtain ⟨z,hz,tail⟩ := hr
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((firstStep h r z).mp hz)
    cases rs with
    | nil => exact .inr ⟨rfl, tail⟩
    | cons a as =>
      obtain ⟨_,ha,_⟩ := tail
      simp [Valid,doneState] at ha

def Quiet := ∀ e, (∃ l, G.ev e = .init l (P.init l)) ∨
    ∃ t, G.ev e = .own t (t,0) 0 .exit

theorem quiet {rs} (h : ∀ t, rs t = [] ∨ rs t = [recExit])
    (ex : P.Executes rs G) : Quiet P G := by
  obtain ⟨n,_,_,ev,_⟩ := ex
  intro e
  specialize ev e
  cases hn : n e with
  | init l =>
    left
    refine ⟨l,?_⟩
    cases he : G.ev e <;> simp [hn,Prog.evAt,he,Event.mapE] at ev; simp [← ev.1,← ev.2]
  | own t i k j =>
    right
    refine ⟨t,?_⟩
    rcases h t with a|a <;> cases i <;> cases k <;> cases j <;>
      simp [hn,Prog.evAt,ownAt,a,recExit] at ev
    cases he : G.ev e <;> simp [he,Event.mapE] at ev
    rcases ev with ⟨rfl,rfl,rfl,rfl⟩
    rfl
  | unit t i u j =>
    rcases h t with a|a <;> cases i <;> simp [hn,Prog.evAt,a,recExit] at ev

theorem clean (q : Quiet P G) (adm : G.Admitted)
    (hi : ∀ l, (P.init l).owed = false) :
    ¬G.Faulty ∧ PreservesReadOnly 0 G ∧
    ∀ a b, ¬G.co a b := by
  have ac (e) : G.acc? e = none := by
    rcases q e with ⟨l,h⟩|⟨t,h⟩ <;> simp [acc?,h]
  have wr (e) (w : G.Writes e) : G.IsInit e := by
    rcases q e with ⟨l,h⟩|⟨t,h⟩
    · exact ⟨_,_,h⟩
    · simp [Writes,h,ac] at w
  have rf (a l b) : ¬G.rf a l b := by
    intro h
    have := (adm.wf.rf_wf a l b h).2.1
    simp [Reads,ac] at this
  have co (a b) : ¬G.co a b := by
    intro h
    obtain ⟨wa,wb,l,ha,hb⟩ := adm.wf.co_wf a b h
    have rev := adm.wf.co_init b a (wr b wb) wa ⟨l,hb,ha⟩
    by_cases eq : b = a
    · subst b; exact adm.wf.co_irrefl a h
    exact adm.wf.co_irrefl a (adm.wf.co_trans a b a h (rev eq) ⟨l,ha,ha⟩)
  have st (e) : G.strong e = false := by
    rcases q e with ⟨l,h⟩|⟨t,h⟩ <;> simp [strong,scope?,h,ac]
  have issue (e) : G.issueOf e = none := by
    rcases q e with ⟨l,h⟩|⟨t,h⟩ <;> simp [issueOf,h]
  refine ⟨?_, fun e _ w n => (n (wr e w)).elim, co⟩
  rintro (bad|⟨y,l,rem,_⟩|⟨w,ow,_⟩)
  · rcases bad with race|left|phase|inv|nc|retry
    · obtain ⟨l,a,b,w,_,n,_⟩ := race
      exact n (wr a w)
    · simp [ReadsLeftover,rf] at left
    · simp [UnwaitedPhase,mbUpdate,upd?,ac] at phase
    · simp [Invalid,ac,co,st] at inv
    · obtain ⟨_,a,_,w,n,_⟩ := nc
      exact n (wr a w)
    · simp [RetryCancel,issue] at retry
  · rcases q y with ⟨x,h⟩|⟨t,h⟩ <;>
      simp [Remote,CancelIn,Issued,issue,In,fp,h,originCta,ctaOf,thOf,Ev.fp] at rem
    exact rem.2.2.2 (congrArg G.home rem.2.1.symm)
  · rcases q w with ⟨l,h⟩|⟨t,h⟩
    · simp [wv,h,hi] at ow
    · simp [wv,h,ac,Val.owed] at ow

def witness : Exec (ids T Nat Nat Loc) (Loc ⊕ T) where
  ev := fun | .inl l => .init l (P.init l) | .inr t => .own t (t,0) 0 .exit
  ro := fun a b => a.1 = b.1 ∧ a.2 < b.2
  rf := fun _ _ _ => False
  co := fun _ _ => False
  sc := fun _ _ => False
  cta := P.cta
  clu := P.clu
  space := P.space
  home := P.home
  answer := P.answer

theorem witnessExec : P.Executes (fun _ => [recExit]) (witness P) := by
  refine ⟨Sum.elim Name.init (fun t => .own t 0 0 0), ?_, ?_, ?_, rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rintro (a|a) (b|b) <;> simp
  · rintro (l|⟨t,i,k,j⟩|⟨t,i,u,j⟩)
    · exact fun _ => ⟨.inl l,rfl⟩
    · cases i <;> cases k <;> cases j <;> simp [Prog.evAt,ownAt,recExit]
    · cases i <;> simp [Prog.evAt,recExit]
  · rintro (l|t) <;> rfl

private theorem acyclic {α : Type} {r : α → α → Prop} (h : ∀ a b, ¬r a b)
    (x : α) : ¬Relation.TransGen r x x := by
  intro path
  cases path with
  | single e => exact h _ _ e
  | tail _ e => exact h _ _ e

theorem admitted : (witness P).Admitted := by
  let W := witness P
  have ac : ∀ e, W.acc? e = none := by rintro (l|t) <;> rfl
  have issue : ∀ e, W.issueOf e = none := by rintro (l|t) <;> rfl
  have rel0 : ∀ e, W.rel e = false := by rintro (l|t) <;> rfl
  have po0 : ∀ a b, ¬W.po a b := by
    rintro (a|a) (b|b) <;> simp [po,W,witness]
  have rf (a l b) : ¬W.rf a l b := id
  have co (a b) : ¬W.co a b := id
  have sc (a b) : ¬W.sc a b := id
  have com (a b) : ¬W.Com a b := by simp [Com,rf,co]
  change W.Admitted
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · constructor
    all_goals try simp [rf,co,sc,Reads,ac]
    all_goals simp [W,witness,ScFence,Writes,acc?,Overlap,In,fp,IsInit]
  · apply acyclic
    intro a b
    simp [Dep,Enables,SameUnit,CompletedBy,Issued,issue,po0,rf,Reads,ac]
    cases b <;> simp [W,witness]
  · simp [WaitsSatisfied,ac]
  · simp [CohCause,com]
  · apply acyclic
    intro a b
    simp [BaseEdge,CausalPo,Sync,Pipe,IssueEdge,RelPattern,rel0,po0,sc,issue]
  · simp [Atomicity,rf]
  · intro S _
    apply acyclic
    simp [po0,com]


theorem safe (h : ∀ t, Starts (P.env t)) (hi : ∀ l, (P.init l).owed = false) :
    P.Safe := by
  refine ⟨?_, ⟨1,?_⟩, ?_⟩
  · rintro ⟨rs,⟨t,s,hr,n,v⟩,_⟩
    rcases prefixRun (h t) hr with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact v _ _ ((firstStep (h t) _ _).mpr rfl)
    · exact n (by simp [Exited,doneState])
  · intro rs runs E H ex adm
    have pre (t) := (prefixRun (h t) (runs.1 t).choose_spec)
    have q := quiet P H (fun t => (pre t).imp And.left And.left) ex
    have nf := (clean P H q adm hi).1
    refine ⟨?_,fun w => nf (.inl w), fun _ => nf⟩
    intro t
    rcases pre t with ⟨eq,_⟩|⟨eq,_⟩ <;> simp [eq]
  · rintro ⟨rs,_,E,H,D,ex,hang,run⟩
    have pre (t) := prefixRun (h t) (run t).choose_spec.1
    have q := quiet P H (fun t => (pre t).imp And.left And.left) ex
    obtain ⟨e,th,nd⟩ := hang.2.2.2.2.1
    obtain ⟨b,⟨_,bl,_⟩,_⟩ := hang.2.2.2.1 e th nd
    rcases q b with ⟨_,eq⟩|⟨_,eq⟩ <;> simp [blocks,acc?,eq] at bl

theorem complete (h : ∀ t, Starts (P.env t)) :
    P.Complete (fun _ => [recExit]) ∧ P.Runs (fun _ => [recExit]) := by
  have run (t) : Run (P.env t) (P.env t).start [recExit] (doneState (P.env t)) :=
    ⟨_,(firstStep (h t) _ _).mpr rfl,rfl⟩
  refine ⟨fun t => ⟨_,run t,.inl (by simp [Exited,doneState])⟩,
    fun t => ⟨_,run t⟩,?_,?_,?_⟩
  · intro t i k j
    cases i <;> cases k <;> cases j <;> simp [ownAt,recExit]
  · intro t i j
    cases i <;> cases j <;> simp [ownAt,recExit]
  · rintro t i c ⟨r,j,eq,_⟩
    cases i <;> cases j <;> simp [ownAt,recExit] at eq

theorem output {rs} (runs : P.Runs rs) (ex : P.Executes rs G) (adm : G.Admitted)
    (h : ∀ t, Starts (P.env t)) (hi : ∀ l, (P.init l).owed = false)
    (hs : ∀ k : Fin 4, P.init (.heap 5 k) = .num 0) :
    PreservesReadOnly 0 G ∧ ReadsOutput G (numOut := 0) Fin.elim0 0 Fin.elim0 := by
  have pre (t) := prefixRun (h t) (runs.1 t).choose_spec
  have q := quiet P G (fun t => (pre t).imp And.left And.left) ex
  obtain ⟨_,frame,co⟩ := clean P G q adm hi
  refine ⟨frame,?_,fun i => i.elim0⟩
  intro k
  obtain ⟨name,_,surj,ev,_⟩ := ex
  obtain ⟨w,hw⟩ := surj (.init (.heap 5 k)) rfl
  have eq : G.ev w = .init (.heap 5 k) (.num 0) := by
    specialize ev w
    cases he : G.ev w <;> simp [he,hw,Prog.evAt,Event.mapE,hs] at ev
    simp [← ev.1,← ev.2]
  refine ⟨w, 0, by simp [Writes, eq], by simp [fp, eq], fun b _ _ => co w b, ?_⟩
  rw [wv, eq]
  fin_cases k <;> rfl

theorem initial (l : KLaunch) (d : KDecoded) (x : Loc) : ((l.prog d).init x).owed = false := by
  cases x <;> simp only [KLaunch.prog,KLaunch.init,Loc.init] <;>
    repeat' first | rfl | split

end SigabaNeo.Hardware.PTX.Return
