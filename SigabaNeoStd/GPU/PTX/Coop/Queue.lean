import SigabaNeoStd.GPU.PTX.Coop.Wave

namespace PtxSym.Block.Coop
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192


/-! Independent register-only intervals outside the first CTA barrier.
Each lane can exhaust its own budget, or the CTA leader can reach the
atomic instruction or the polling loop first. -/
variable {n : ℕ} {P : Machine (Threads n)} {x y : State (Threads n)}
  {c : Fin n} {t : Threads n} {k : ℕ} {s z : Thread} {e : Event (Threads n)}

def Pending (P : Machine (Threads n)) (t : Threads n) (Q : Thread → Prop) (k : ℕ)
    (x : State (Threads n)) :=
  ∃ z, Q z ∧ (rule P (· = t) 0 blank blank).Runs (fun y => y.thread t = z) k x

variable {Q : Thread → Prop}

theorem Pending.start {m m' : Mem} (a : Lane P t blank m m' (x.thread t) z blank) (h : Q z) :
    ∃ k, Pending P t Q k x := by
  obtain ⟨k,r⟩ := a
  refine ⟨k,z,h,(r x ?_).map (fun y hy => (hy.threads t rfl).symm)⟩
  exact ⟨by rintro _ rfl; rfl,fun _ h => h.elim⟩

theorem Pending.stable (a : Pending P t Q k x) (eq : x.thread t = y.thread t) :
    Pending P t Q k y := by
  obtain ⟨z,h,r⟩ := a
  exact ⟨z,h,r.stable ⟨by rintro _ rfl;exact eq, fun _ h => h.elim id id |>.elim⟩
    (fun _ _ _ => Agreement.trans)⟩

theorem Pending.finished (a : Pending P t Q 0 x) : Q (x.thread t) := by
  obtain ⟨z,h,r⟩ := a
  rw [r x (Agreement.refl x)]
  exact h

theorem Pending.spec (a : Pending P t Q k x) :
    ∃ z, Lane P t blank x.mem x.mem (x.thread t) z blank ∧ Q z := by
  obtain ⟨z,h,r⟩ := a
  refine ⟨z,⟨k,fun v hv => ?_⟩,h⟩
  have run := r.stable (y := v) ⟨by rintro _ rfl;exact hv.threads _ rfl,fun _ h => (h.elim id id).elim⟩
    (fun _ _ _ => Agreement.trans)
  exact run.map fun y hy => ⟨by rintro _ rfl;exact hy.symm,fun _ h => h.elim⟩

theorem Pending.can (a : Pending P t Q (k+1) x) : ∃ r y, Next P x (t,.single r) y := by
  obtain ⟨_,_,run⟩ := a
  obtain ⟨⟨j,r⟩,y,⟨eq,le⟩,step⟩ := (run x (Agreement.refl x)).1
  change j = t at eq
  subst j
  cases r with
  | single r => exact ⟨_,_,step⟩
  | meet sc => cases sc <;> cases le

theorem Pending.step {r : StepOut Loc} (a : Pending P t Q (k+1) x)
    (he : Next P x (t,.single r) y) :
    effect (· = t) blank blank x (t,.single r) y ∧ Pending P t Q k y := by
  obtain ⟨z,h,run⟩ := a
  obtain ⟨eff,after⟩ := (run x (Agreement.refl x)).2 (t,.single r) y ⟨rfl,le_rfl⟩ he
  exact ⟨eff,z,h,after⟩

theorem Pending.outside (a : Pending P t Q k x)
    (endpoints : ∀ s, Q s → ∀ sc, ¬reached (P.env t) s sc) (sc : Block.Scope) :
    ¬reached (P.env t) (x.thread t) sc := by
  cases k with
  | zero => exact endpoints _ a.finished sc
  | succ k =>
    obtain ⟨_,_,step⟩ := a.can
    exact step.1 sc

abbrev Condition (n : ℕ) := Threads n → Thread → Prop

def Queue (P : Machine (Threads n)) (c : Fin n) (F : Condition n) (k : ℕ)
    (x : State (Threads n)) : Prop :=
  ∃ f : Fin 256 → ℕ, (∑ j, f j) = k ∧ ∀ j, Pending P (c,j) (F (c,j)) (f j) x

variable {F G : Condition n}

theorem Queue.start (run : ∀ t, blockOf c t → ∃ z,
    Lane P t blank x.mem x.mem (x.thread t) z blank ∧ F t z) :
    ∃ k, Queue P c F k x := by
  have all (j : Fin 256) : ∃ k, Pending P (c,j) (F (c,j)) k x := by
    obtain ⟨_,go,h⟩ := run (c,j) rfl
    exact Pending.start go h
  choose f hf using all
  exact ⟨_,f,rfl,hf⟩

theorem Queue.stable (a : Queue P c F k x)
    (eq : ∀ t, blockOf c t → x.thread t = y.thread t) : Queue P c F k y := by
  obtain ⟨f,rfl,h⟩ := a
  exact ⟨f,rfl,fun j => (h j).stable (eq _ rfl)⟩

def Terminal (P : Machine (Threads n)) (c : Fin n) (F : Condition n) :=
  (∀ s, F (c,0) s → ∀ sc, ¬reached (P.env (c,0)) s sc) ∧
  (∀ j, j ≠ 0 → ∀ s, F (c,j) s → reached (P.env (c,j)) s .cta)

theorem Queue.can (a : Queue P c F k x)
    (lead : F (c,0) (x.thread (c,0)) → ∃ e y, Next P x e y) :
    ∃ e y, Next P x e y := by
  obtain ⟨f,_,h⟩ := a
  have h0 := h 0
  cases eq : f 0 with
  | zero => rw [eq] at h0;exact lead h0.finished
  | succ i =>
    rw [eq] at h0
    obtain ⟨_,_,he⟩ := h0.can
    exact ⟨_,_,he⟩

/-- All followers have residual traces to the same CTA barrier even
when the leader arrives ahead of them. -/
def Followers (P : Machine (Threads n)) (c : Fin n) (F : Condition n) (x : State (Threads n)) :=
  ∀ t, blockOf c t → t.2 ≠ 0 → ∃ z, Lane P t blank x.mem x.mem (x.thread t) z blank ∧ F t z

theorem Queue.step (a : Queue P c F k x) (full : Geometry P) (stop : Terminal P c F)
    (hc : blockOf c e.1) (he : Next P x e y) :
    (effect (blockOf c) blank blank x e y ∧ ∃ k' < k, Queue P c F k' y) ∨
    (e.1 = (c,0) ∧ F (c,0) (x.thread (c,0)) ∧ Followers P c F y) := by
  obtain ⟨f,rfl,h⟩ := a
  rcases e with ⟨⟨b,j⟩,op⟩
  change b = c at hc
  subst b
  cases op with
  | meet sc =>
    exfalso
    cases sc with
    | cta =>
      exact (h 0).outside stop.1 .cta
        (he.2.1 (c,0) ((full.blockMember (t := (c,j)) rfl _).mpr rfl)).2.1
    | warp =>
      -- Only the arrival interval must be free of warp barriers. The
      -- same kernel can contain warp-local transforms between arrivals.
      have atWarp := (he.2.1 (c,j) (part_self ..)).2.1
      have lane := h j
      cases eq : f j with
      | zero =>
        rw [eq] at lane
        by_cases hj : j = 0
        · subst j
          exact stop.1 _ lane.finished .warp atWarp
        · have atCta := stop.2 j hj _ lane.finished
          unfold reached at atCta atWarp
          rw [atCta] at atWarp
          cases atWarp
      | succ i =>
        rw [eq] at lane
        obtain ⟨_,_,move⟩ := lane.can
        exact move.1 .warp atWarp
  | single r =>
    have lane := h j
    cases eq : f j with
    | zero =>
      rw [eq] at lane
      by_cases zero : j = 0
      · subst j
        refine .inr ⟨rfl,lane.finished,?_⟩
        rintro ⟨d,i⟩ (hd : d = c) ne
        subst d
        exact ((h i).stable (he.2.2.2 (c,i) (by simp [show i ≠ 0 from ne])).symm).spec
      · exact (he.1 _ (stop.2 j zero _ lane.finished)).elim
    | succ i =>
      rw [eq] at lane
      obtain ⟨eff,more⟩ := lane.step he
      refine .inl ⟨eff.mono (by rintro _ rfl; rfl) (fun _ => id) (fun _ => id),
        ∑ t, Function.update f j i t,?_,Function.update f j i,rfl,?_⟩
      · apply Finset.sum_lt_sum _ ⟨j,Finset.mem_univ _,by simp [eq]⟩
        intro t _
        by_cases ne : t = j
        · subst t;simp [eq]
        · rw [Function.update_of_ne ne]
      · intro t
        by_cases ne : t = j
        · subst t;simpa using more
        · rw [Function.update_of_ne ne]
          exact (h t).stable (he.2.2.2 _ (by simp [ne])).symm

end PtxSym.Block.Coop
