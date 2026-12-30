import SigabaNeoStd.GPU.PTX.Coop.Poll
import SigabaNeoStd.GPU.PTX.Coop.Queue

namespace PtxSym.Block.Coop
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192


/-! Only thread zero of each block accesses the grid counter. Its
two remaining intervals are ordinary PTX instructions, one leading
to the acquire loop and one leading back to its siblings. -/
variable {n : ℕ} [NeZero n] {P : Machine (Threads n)} {x y z : State (Threads n)}
  {c : Fin n} {s : Thread} {h old : Bool} {k v : ℕ} {e : Event (Threads n)}

def MoveTo (P : Machine (Threads n)) (t : Threads n) (Q : Thread → Prop) (s : Thread) :=
  ∀ m, ∃ z, Lane P t blank m m s z blank ∧ Q z

def AtAdd (P : Machine (Threads n)) (h : Bool) (c : Fin n) (s : Thread)
    (Q : Thread → Prop) :=
  let E := P.env (c,0)
  ∃ ptrReg dst src addr, s.fault = false ∧ E.code[s.pc]? = some (none,addInstr ptrReg dst src) ∧
    s.val E (counterAddr ptrReg) = some addr ∧ s.regs src = some (delta c) ∧
    E.bytes .generic 4 4 addr = some locations ∧
    ∀ v, Sense h v → MoveTo P (c,0) Q (s.set dst v).adv

def AtPoll (P : Machine (Threads n)) (old : Bool) (c : Fin n) (s : Thread)
    (Q : Thread → Prop) :=
  let E := P.env (c,0)
  ∃ ptrReg dst pred addr, s.fault = false ∧ E.code[s.pc]? = some (none,spinInstr ptrReg old dst pred) ∧
    s.val E (counterAddr ptrReg) = some addr ∧ E.bytes .generic 4 4 addr = some locations ∧
    ∀ v, Sense (!old) v → MoveTo P (c,0) Q (afterPoll s old dst pred v)

structure Gate (P : Machine (Threads n)) (h : Bool) where
  sent : Fin n → Thread → Prop
  poll : Fin n → Thread → Prop
  rest : Condition n
  add : ∀ c s, sent c s → AtAdd P h c s (poll c)
  wait : ∀ c s, poll c s → AtPoll P h c s (rest (c,0))
  ready : ∀ t s, rest t s → s.fault = false ∧ reached (P.env t) s .cta

namespace Gate

def before (g : Gate P h) (t : Threads n) := if t.2 = 0 then g.sent t.1 else g.rest t
def after (g : Gate P h) (t : Threads n) := if t.2 = 0 then g.poll t.1 else g.rest t

theorem first (g : Gate P h) (c : Fin n) : Terminal P c g.before := by
  constructor
  · intro s a sc
    obtain ⟨_,_,_,_,_,ins,_⟩ := g.add c s a
    cases sc <;> simp [reached,ins,addInstr]
  · intro j ne s a
    rw [before,ite_eq_right ne] at a
    exact (g.ready _ _ a).2

theorem second (g : Gate P h) (c : Fin n) : Terminal P c g.after := by
  constructor
  · intro s a sc
    obtain ⟨_,_,_,_,_,ins,_⟩ := g.wait c s a
    cases sc <;> simp [reached,ins,spinInstr]
  · intro j ne s a
    rw [after,ite_eq_right ne] at a
    exact (g.ready _ _ a).2

omit [NeZero n] in
private theorem can {t : Threads n} {r : StepOut Loc} {z : Thread} {m : Mem}
    (idle : ∀ sc, ¬reached (P.env t) (x.thread t) sc)
    (valid : Valid (P.env t) (x.thread t) r z) (tr : Transfer x.mem r m) : ∃ e y, Next P x e y := by
  exact ⟨(t,.single r),⟨Function.update x.thread t z,m⟩,idle,
    by simpa only [Function.update_self] using valid,tr,fun _ ne => Function.update_of_ne ne _ _⟩

theorem addCan (g : Gate P h) (a : Queue P c g.before k x) (hv : Sense h v)
    (hmem : Has x.mem v) : ∃ e y, Next P x e y := by
  apply a.can
  intro lead
  obtain ⟨_,_,_,_,hf,hc,ha,hs,ptr,_⟩ := g.add c _ lead
  exact can ((g.first c).1 _ lead) (add_ok hf hc ha hs ptr hv.1 hmem).1
    (add_transfer hmem hv.1 c)

theorem pollCan (g : Gate P old) (a : Queue P c g.after k x) (hv : Sense h v)
    (hmem : Has x.mem v) (ne : old ≠ h) : ∃ e y, Next P x e y := by
  apply a.can
  intro lead
  obtain ⟨_,_,_,_,hf,hc,ha,ptr,_⟩ := g.wait c _ lead
  exact can ((g.second c).1 _ lead) (spin_ok hf hc ha ptr hv hmem).1
    (spin_transfer hv hmem ne)

theorem addStep (g : Gate P h) (a : Queue P c g.before k x) (full : Geometry P)
    (hv : Sense h v) (hmem : Has x.mem v) (hc : blockOf c e.1) (he : Next P x e y) :
    (effect (blockOf c) blank blank x e y ∧ ∃ k' < k, Queue P c g.before k' y) ∨
    (effect (blockOf c) (fun _ => True) stat x e y ∧ Has y.mem ((v + delta c) % 2^32) ∧
      ∃ k', Queue P c g.after k' y) := by
  rcases a.step full (g.first c) hc he with step|⟨eq,lead,others⟩
  · exact .inl step
  right
  obtain ⟨ptrReg,dst,src,addr,hf,hcode,ha,hs,ptr,go⟩ := g.add c _ lead
  obtain ⟨t,op⟩ := e
  change t = (c,0) at eq
  subst t
  cases op with
  | meet sc => exact ((g.first c).1 _ lead sc (he.2.1 _ (part_self ..)).2.1).elim
  | single r =>
    obtain ⟨rfl,hy,hm⟩ := (add_ok hf hcode ha hs ptr hv.1 hmem).2 _ _ _ he.2.1 he.2.2.1
    refine ⟨⟨⟨fun u ne => (he.2.2.2 u (fun e => ne (by rw [e];rfl))).symm,
      fun l hn => by rw [hm];exact updated_outside _ _ _ hn⟩,add_fits _ _⟩,
      by rw [hm];exact updated _ _,Queue.start ?_⟩
    rintro ⟨d,j⟩ (hd : d = c)
    subst d
    by_cases z : j = 0
    · subst j
      rw [hy]
      exact go v hv y.mem
    · have f := others (c,j) rfl z
      simpa only [before,after,ite_eq_right z] using f

theorem pollStep (g : Gate P old) (a : Queue P c g.after k x) (full : Geometry P)
    (hv : Sense h v) (hmem : Has x.mem v) (hc : blockOf c e.1) (he : Next P x e y) :
    (effect (blockOf c) blank blank x e y ∧ ∃ k' < k, Queue P c g.after k' y) ∨
    (old ≠ h ∧ effect (blockOf c) (fun _ => True) blank x e y ∧
      ∃ z, Spec P (blockOf c) 2 blank blank y z ∧ z.mem = y.mem ∧
        ∀ t, blockOf c t → g.rest t (z.thread t)) := by
  rcases a.step full (g.second c) hc he with step|⟨eq,lead,others⟩
  · exact .inl step
  right
  obtain ⟨ptrReg,dst,pred,addr,hf,hcode,ha,ptr,go⟩ := g.wait c _ lead
  obtain ⟨t,op⟩ := e
  change t = (c,0) at eq
  subst t
  cases op with
  | meet sc => exact ((g.second c).1 _ lead sc (he.2.1 _ (part_self ..)).2.1).elim
  | single r =>
    obtain ⟨rfl,hy,hm,ne⟩ := (spin_ok hf hcode ha ptr hv hmem).2 _ _ _ he.2.1 he.2.2.1
    have all (j : Fin 256) : ∃ z, Lane P (c,j) blank y.mem y.mem (y.thread (c,j)) z blank ∧
        g.rest (c,j) z := by
      by_cases z : j = 0
      · subst j
        rw [hy]
        have hv' : Sense (!old) v := by rwa [show (!old) = h by cases old <;> cases h <;> first | rfl | contradiction]
        exact go v hv' y.mem
      · have f := others (c,j) rfl z
        simpa only [after,ite_eq_right z] using f
    choose ends runs ready using all
    let z : State (Threads n) := ⟨fun t => ends t.2,y.mem⟩
    have done : ∀ t, blockOf c t → g.rest t (z.thread t) := by
      rintro ⟨d,j⟩ (hd : d = c);subst d;exact ready j
    refine ⟨ne,⟨⟨fun u hn => (he.2.2.2 u (fun e => hn (by rw [e];rfl))).symm,
      fun _ _ => by rw [hm]⟩,spin_fits _ _ _⟩,z,?_,rfl,done⟩
    apply blockLanes full (fun _ => blank) (fun _ => blank)
      (fun _ _ _ => id) (by intro l; simp [blank]) (fun _ _ _ _ _ h => h.elim)
      _ (fun t ht => .inr ⟨.cta,by decide,(g.ready _ _ (done t ht)).2⟩)
    rintro ⟨d,j⟩ (hd : d = c)
    subst d;exact runs j

end Gate

end PtxSym.Block.Coop
