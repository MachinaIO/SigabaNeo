import SigabaNeoStd.GPU.PTX.Coop.Signal

namespace PtxSym.Block.Coop
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192


/-! A phase begins with the unfinished release of the previous barrier,
then runs one CTA computation, and finally announces its arrival. The
first phase may start directly with its computation and the final phase
may end with all threads stopped. -/

variable {n O : ℕ} [NeZero n] {P : Machine (Threads n)} {x y z : State (Threads n)}
  {h live b : Bool} {c d : Fin n} {v i j : ℕ} {e : Event (Threads n)}

def EndBlock (P : Machine (Threads n)) (c : Fin n) (x : State (Threads n)) :=
  ∀ t, blockOf c t → (x.thread t).pc = (P.env t).code.length ∧ (x.thread t).fault = false

omit [NeZero n] in
theorem EndBlock.stable (a : EndBlock P c x)
    (eq : ∀ t, blockOf c t → x.thread t = y.thread t) : EndBlock P c y := by
  intro t ht;rw [← eq t ht];exact a _ ht

omit [NeZero n] in
theorem EndBlock.idle (a : EndBlock P c x) (hc : blockOf c e.1)
    (step : Next P x e y) : False := by
  have h : Waiting P 2 e.1 (x.thread e.1) := .inl (a _ hc).1
  exact h.no_move (a := e.2) (by rcases e with ⟨_,_|(_|_)⟩ <;> simp [level]) step

def Gate.empty (P : Machine (Threads n)) (h : Bool) : Gate P h :=
  ⟨fun _ _ => False, fun _ _ => False, fun _ _ => False, fun _ _ a => a.elim,
    fun _ _ a => a.elim, fun _ _ a => a.elim⟩

structure Job (P : Machine (Threads n)) (h : Bool) where
  prev : Gate P (!h)
  next : Gate P h
  live : Bool
  read : Region n
  write : Region n
  result : Region n
  written : ∀ c l, result c l → write c l
  source : Mem
  target : Mem

namespace Job

variable {J : Job P h} {k : ℕ}

def Input (J : Job P h) (c : Fin n) (m : Mem) :=
  ∀ l, J.read c l → J.source l = m l

structure Output (J : Job P h) (c : Fin n) (m : Mem) : Prop where
  old : ∀ l, J.read c l → ¬J.write c l → J.source l = m l
  new : ∀ l, J.result c l → J.target l = m l

theorem Output.keep {m m' : Mem} (a : J.Output c m)
    (same : ∀ l, J.read c l ∨ J.write c l → m l = m' l) : J.Output c m' :=
  ⟨fun l hl hn => (a.old l hl hn).trans (same l (.inl hl)),
    fun l hl => (a.new l hl).trans (same l (.inr (J.written c l hl)))⟩

def Ready (J : Job P h) (c : Fin n) (x : State (Threads n)) :=
  if J.live then ∃ k, Queue P c J.next.before k x else EndBlock P c x

theorem Ready.keep (a : J.Ready c x) (eq : ∀ t, blockOf c t → x.thread t = y.thread t) :
    J.Ready c y := by
  unfold Ready at *
  split at a <;> rename_i e
  · obtain ⟨k,q⟩ := a
    rw [ite_eq_left e];exact ⟨k,q.stable eq⟩
  · rw [ite_eq_right e];exact a.stable eq

def Body (J : Job P h) (c : Fin n) (x : State (Threads n)) :=
  ∃ y, Spec P (blockOf c) 2 (J.read c) (J.write c) x y ∧
    (∀ l, J.result c l → J.target l = y.mem l) ∧ J.Ready c y

def Resume (J : Job P h) :=
  ∀ c x, J.Input c x.mem → (∀ t, blockOf c t → J.prev.rest t (x.thread t)) →
    J.Body c (Block.advance x)

def Running (J : Job P h) (c : Fin n) (k : ℕ) (x : State (Threads n)) :=
  (rule P (blockOf c) 2 (J.read c) (J.write c)).Runs
    (fun y => J.Output c y.mem ∧ J.Ready c y) k x

theorem Body.run (a : J.Body c x) (pre : J.Input c x.mem) : ∃ k, J.Running c k x := by
  obtain ⟨y,⟨k,run⟩,out,done⟩ := a
  let f := fun z : State (Threads n) => ∀ l, J.read c l → ¬J.write c l → J.source l = z.mem l
  have protect := (run x (Agreement.refl x)).protect (H := f) (fun l hl _ => pre l hl)
    (S := J.read c) (U := J.write c) (fun _ => id) (fun _ => id)
    (fun _ _ b a l hl hn => (a _ hl hn).trans (b.bytes l (.inl hl)))
    (fun _ _ _ b a l hl hn => (a _ hl hn).trans (b.1.bytes l hn))
  refine ⟨k,protect.map ?_⟩
  rintro z ⟨hz,old⟩
  exact ⟨⟨old,fun l hl => (out l hl).trans (hz.bytes l (J.written c _ hl))⟩,done.keep hz.threads⟩

theorem Resume.start (res : J.Resume) (full : Geometry P) (pre : J.Input c x.mem)
    (head : Spec P (blockOf c) 2 blank blank x z) (eq : z.mem = x.mem)
    (ready : ∀ t, blockOf c t → J.prev.rest t (z.thread t)) : J.Body c x := by
  have arrive := head.blockSync full (fun t ht => J.prev.ready t _ (ready t ht))
  obtain ⟨y,run,mem,done⟩ := res c z (by rw [eq]; exact pre) ready
  refine ⟨y,?_,mem,done⟩
  simpa only [blank,false_or] using arrive.seq run (fun l _ _ => congrFun eq.symm l) (fun _ h => h.elim)

inductive Task (J : Job P h) (c : Fin n) : Bool → ℕ → ℕ → State (Threads n) → Prop where
  | wake {k : ℕ} {x : State (Threads n)} (mem : J.Input c x.mem)
      (pending : Queue P c J.prev.after k x) : J.Task c false 3 k x
  | work {k : ℕ} {x : State (Threads n)} (run : J.Running c (k+1) x) : J.Task c false 2 k x
  | send {k : ℕ} {x : State (Threads n)} (active : J.live = true) (out : J.Output c x.mem)
      (q : Queue P c J.next.before k x) : J.Task c false 1 k x
  | wait {k : ℕ} {x : State (Threads n)} (active : J.live = true) (out : J.Output c x.mem)
      (q : Queue P c J.next.after k x) : J.Task c true 0 k x
  | done {x : State (Threads n)} (endOfGrid : J.live = false) (out : J.Output c x.mem)
      (stop : EndBlock P c x) : J.Task c true 0 0 x

theorem Task.keep (a : J.Task c b i j x) (eq : Frame J.read J.write c x y) :
    J.Task c b i j y := by
  cases a with
  | wake mem q =>
    exact .wake (fun l h => (mem l h).trans (eq.bytes _ (.inl h))) (q.stable eq.threads)
  | work run => exact .work (Rule.Runs.stable run eq (fun _ _ _ => Agreement.trans))
  | send active out q => exact .send active (out.keep eq.bytes) (q.stable eq.threads)
  | wait active out q => exact .wait active (out.keep eq.bytes) (q.stable eq.threads)
  | done endOfGrid out stop => exact .done endOfGrid (out.keep eq.bytes) (stop.stable eq.threads)

theorem Task.can (a : J.Task c false i j x) (hv : Sense h v) (hm : Has x.mem v) :
    ∃ e y, Next P x e y := by
  cases a with
  | wake _ q => exact J.prev.pollCan q hv hm (by cases h <;> decide)
  | work run =>
    obtain ⟨a,y,_,step⟩ := (run x (Agreement.refl _)).1
    exact ⟨a,y,step⟩
  | send _ _ q => exact J.next.addCan q hv hm

theorem Running.first (r : J.Running c k x) :
    ∃ b i j, J.Task c b i j x ∧ (i < 2 ∨ i = 2 ∧ j+1 = k) ∧ (b = false ∨ J.live = false) := by
  cases k with
  | succ k => exact ⟨_,_,_,.work r,Or.inr ⟨rfl,rfl⟩,.inl rfl⟩
  | zero =>
    obtain ⟨out,ready⟩ := r x (Agreement.refl _)
    cases a : J.live
    · rw [Ready,a,ite_eq_right (by decide)] at ready
      exact ⟨_,_,_,.done a out ready,.inl (by decide),.inr rfl⟩
    · rw [Ready,a,ite_eq_left rfl] at ready
      obtain ⟨_,q⟩ := ready
      exact ⟨_,_,_,.send a out q,.inl (by decide),.inl rfl⟩

end Job

end PtxSym.Block.Coop
