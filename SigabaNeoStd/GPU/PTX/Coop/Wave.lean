import SigabaNeoStd.GPU.PTX.Coop.Counter

namespace PtxSym.Block.Coop
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192


/-! Joining CTAs at a reusable software grid barrier. A CTA that
has executed its atomic addition may still perform other steps while
the rest of the grid arrives. Each ordinary step decreases a local
budget. Each change of local phase can give a fresh finite budget. -/

variable {n O : ℕ} [NeZero n] {P : Machine (Threads n)} {x y z : State (Threads n)}
  {h live b : Bool} {c d : Fin n} {v i j : ℕ} {e : Event (Threads n)}

abbrev Region (n : ℕ) := Fin n → Loc → Prop
abbrev Progress (n : ℕ) := Fin n → Bool → ℕ → ℕ → State (Threads n) → Prop

def Frame (R W : Region n) (c : Fin n) (x y : State (Threads n)) :=
  Agreement (blockOf c) (fun l => R c l ∨ W c l) x y

def Touch (W : Region n) (c : Fin n) (x : State (Threads n)) (e : Event (Threads n))
    (y : State (Threads n)) :=
  effect (blockOf c) (fun _ => True) (fun l => W c l ∨ stat l) x e y

def Advances (live : Bool) (task : Progress n) (c : Fin n) (b : Bool) (i j old : ℕ)
    (y : State (Threads n)) :=
  ∃ b' i' j', task c b' i' j' y ∧ (i' < i ∨ i' = i ∧ j' < j) ∧
    (b' = b ∧ Has y.mem old ∨ b = false ∧ b' = true ∧
      Has y.mem (if live then (old + delta c) % 2^32 else old))

structure Separate (P : Machine (Threads n)) (O : ℕ) (R W : Region n) : Prop where
  safe : ∀ c l, W c l → writable P O l
  free : ∀ c l, R c l ∨ W c l → ¬stat l
  apart : ∀ c d l, W c l → R d l ∨ W d l → c = d

structure Phase (P : Machine (Threads n)) (h live : Bool) (R W : Region n)
    (task : Progress n) : Prop where
  stable : ∀ {c b i j x y}, task c b i j x → Frame R W c x y → task c b i j y
  can : ∀ {c i j x v}, task c false i j x → Sense h v → Has x.mem v → ∃ e y, Next P x e y
  step : ∀ {c b i j x e y v}, task c b i j x → Sense h v → Has x.mem v →
    blockOf c e.1 → Next P x e y → Touch W c x e y ∧ Advances live task c b i j v y

variable {R W : Region n} {task : Progress n} {post : State (Threads n) → Prop}

omit [NeZero n] in
theorem Separate.frame (s : Separate P O R W) (f : Touch W c x e y) (ne : d ≠ c) :
    Frame R W d x y :=
  f.1.restrict (fun _ hd hc => ne (hd.symm.trans hc))
    (fun l hd hw => hw.elim (fun w => ne (s.apart _ _ _ w hd).symm) (s.free d l hd))

omit [NeZero n] in
theorem Separate.effect (s : Separate P O R W) (f : Touch W c x e y) :
    effect (fun _ => True) (fun _ => True) (writable P O) x e y := by
  apply f.mono (fun _ _ => trivial) (fun _ => id)
  rintro _ (w|⟨_,_,rfl⟩)
  · exact s.safe _ _ w
  · rfl

omit [NeZero n] in
private theorem less {f : Fin n → ℕ} (h : i < f c) :
    ∑ d, Function.update f c i d < ∑ d, f d := by
  apply Finset.sum_lt_sum _ ⟨c,Finset.mem_univ _,by simpa using h⟩
  intro d _
  by_cases e : d = c
  · subst d;simpa using h.le
  · rw [Function.update_of_ne e]

private theorem next {a : Finset (Fin n)} (hmax : n < 2^31)
    (go : Advances live task c (decide (c ∈ a)) i j (counter h live a) y) :
    ∃ a' : Finset (Fin n), ∃ i' j', task c (decide (c ∈ a')) i' j' y ∧ (i' < i ∨ i' = i ∧ j' < j) ∧
      Has y.mem (counter h live a') ∧ ∀ d ≠ c, decide (d ∈ a') = decide (d ∈ a) := by
  obtain ⟨flag,k,m,t,small,(⟨rfl,hs⟩|⟨hb,rfl,hs⟩)⟩ := go
  · exact ⟨a,k,m,t,small,hs,fun _ _ => rfl⟩
  · have neg : c ∉ a := of_decide_eq_false hb
    refine ⟨insert c a,k,m,by simpa using t,small,?_,?_⟩
    · rwa [counter_insert hmax live h neg]
    · intro d hd;simp [hd]

private theorem complete (hmax : n < 2^31) (sep : Separate P O R W)
    (ph : Phase P h live R W task)
    (after : ∀ y, Has y.mem (base (advance live h)) →
      (∀ c, ∃ i j, task c true i j y) → Total P O post y)
    (x : State (Threads n)) (a : Finset (Fin n)) (f g : Fin n → ℕ)
    (status : Has x.mem (counter h live a))
    (run : ∀ c, task c (decide (c ∈ a)) (f c) (g c) x) :
    Total P O post x := by
  classical
  by_cases done : a = Finset.univ
  · subst a
    rw [counter_full hmax] at status
    exact after x status (fun c => ⟨f c,g c,by simpa using run c⟩)
  have sense := counter_sense hmax live h done
  have step (e : Event (Threads n)) (y : State (Threads n)) (he : Next P x e y) :=
    ph.step (run e.1.1) sense status (show blockOf e.1.1 e.1 from rfl) he
  refine .more ?_ (fun e y he => sep.effect (step e y he).1) ?_
  · have ex : ∃ c, c ∉ a := by
      by_contra! z
      exact done (Finset.eq_univ_of_forall z)
    obtain ⟨c,hc⟩ := ex
    have r := run c
    simp only [hc,decide_false] at r
    exact ph.can r sense status
  · intro e y he
    obtain ⟨touch,go⟩ := step e y he
    obtain ⟨a',i',j',hc,lt,hv,same⟩ := next hmax go
    apply complete hmax sep ph after y a' (Function.update f e.1.1 i') (Function.update g e.1.1 j') hv
    intro c
    by_cases eq : c = e.1.1
    · subst c;simpa using hc
    · rw [same _ eq,Function.update_of_ne eq,Function.update_of_ne eq]
      exact ph.stable (run c) (sep.frame touch eq)
termination_by (∑ c, f c, ∑ c, g c)
decreasing_by
  rcases lt with l|⟨rfl,l⟩
  · exact Prod.Lex.left _ _ (less l)
  · rw [Function.update_eq_self]
    exact Prod.Lex.right _ (less l)

theorem Phase.run (ph : Phase P h live R W task) (hmax : n < 2^31) (sep : Separate P O R W)
    (initial : Has x.mem (base h)) (start : ∀ c, ∃ i j, task c false i j x)
    (after : ∀ y, Has y.mem (base (advance live h)) →
      (∀ c, ∃ i j, task c true i j y) → Total P O post y) : Total P O post x := by
  choose f g run using start
  exact complete hmax sep ph after x ∅ f g (by rw [counter_empty];exact initial)
    (fun c => by simpa using run c)

end PtxSym.Block.Coop
