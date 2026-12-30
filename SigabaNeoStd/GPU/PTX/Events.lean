import SigabaNeoStd.GPU.PTX

namespace PtxSym
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-- One trace per thread for both serial and parallel executions. -/
abbrev Trace := List (StepOut Loc)

variable {T E : Type} {P : Prog T Nat Nat Loc Reg}

variable {issued : T → Trace} {G : Exec (ids T Nat Nat Loc) E}
private theorem evAt_unit_ne_init {rs : T → Trace} {t : T} {i u j : ℕ} {l : Loc} {v : Val}
    (h : P.evAt rs (.unit t i u j) = some (.init l v)) : False := by
  simp only [Prog.evAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with ⟨_, _, _, _, _, _, hEq⟩

private theorem evAt_unit_ne_own {rs : T → Trace} {t t0 : T} {i u j k : ℕ} {r : T × ℕ} {o : Ev Loc}
    (h : P.evAt rs (.unit t i u j) = some (.own t0 r k o)) : False := by
  simp only [Prog.evAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with ⟨_, _, _, _, _, _, hEq⟩

/-- The event of a one-event record. -/
theorem event_at (ex : P.Executes issued G) {t : T} {i : ℕ} {o : Ev Loc}
    (h : (issued t)[i]? = some ⟨[[o]], []⟩) : ∃ e, G.ev e = .own t (t, i) 0 o := by
  obtain ⟨name, _, hsurj, hev, _⟩ := ex
  have hown : ownAt issued t i 0 0 = some o := by simp [ownAt, h]
  obtain ⟨e, he⟩ := hsurj (.own t i 0 0) (by simp [Prog.evAt, hown])
  refine ⟨e, ?_⟩
  have ev := hev e
  cases h' : G.ev e <;> simp [he, Prog.evAt, hown, h', Event.mapE] at ev
  rcases ev with ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- The event of a one-event record is unique. -/
theorem event_unique (ex : P.Executes issued G) {t : T} {i : ℕ} {o o1 o2 : Ev Loc} {a b : E}
    (h : (issued t)[i]? = some ⟨[[o]], []⟩)
    (ha : G.ev a = .own t (t, i) 0 o1) (hb : G.ev b = .own t (t, i) 0 o2) : a = b := by
  obtain ⟨name, hinj, _, hev, _⟩ := ex
  have key : ∀ {c : E} {o'}, G.ev c = .own t (t, i) 0 o' → name c = .own t i 0 0 := by
    intro c o' hc
    have evc := hev c
    cases hn : name c with
    | init _ => simp [hn, Prog.evAt, hc, Event.mapE] at evc
    | unit _ _ _ _ => rw [hn, hc] at evc; exact (evAt_unit_ne_own evc).elim
    | own t' i' k' j' =>
      simp only [hn, Prog.evAt, hc, Event.mapE, Option.map_eq_some_iff] at evc
      obtain ⟨e0, hit, he0⟩ := evc
      injection he0 with et hi hk _; subst et; injection hi with _ hi; subst hi; subst hk
      cases j' <;> simp [ownAt, h] at hit; rfl
  exact hinj ((key ha).trans (key hb).symm)

/-- The record of an own event. -/
theorem record_at (ex : P.Executes issued G) {e : E} {t : T} {r : T × ℕ} {k : ℕ} {o : Ev Loc}
    (h : G.ev e = .own t r k o) : r = (t, r.2) ∧
      ∃ (rec : StepOut Loc) (blk : List (Ev Loc)) (j : ℕ), (issued t)[r.2]? = some rec ∧ rec.own[k]? = some blk ∧ blk[j]? = some o := by
  obtain ⟨name, _, _, hev, _⟩ := ex
  have ev := hev e
  cases hn : name e with
  | init _ => simp [hn, Prog.evAt, h, Event.mapE] at ev
  | unit _ _ _ _ => rw [hn, h] at ev; exact (evAt_unit_ne_own ev).elim
  | own t' i' k' j' =>
    simp only [hn, Prog.evAt, h, Event.mapE, Option.map_eq_some_iff] at ev
    obtain ⟨e0, hit, he0⟩ := ev
    injection he0 with et hi hk ho; subst et; subst hi; subst hk; subst ho
    simp [ownAt, Option.bind_eq_some_iff] at hit
    obtain ⟨rec, hr, b, hb, hj⟩ := hit
    exact ⟨rfl, rec, b, j', hr, hb, hj⟩

theorem init_val (ex : P.Executes issued G) {e : E} {l : Loc} {v : Val} (h : G.ev e = .init l v) : v = P.init l := by
  obtain ⟨name, _, _, hev, _⟩ := ex
  have ev := hev e
  cases hn : name e with
  | init u => simp [hn, Prog.evAt, h, Event.mapE] at ev; rw [← ev.2, ev.1]
  | unit _ _ _ _ => rw [hn, h] at ev; exact (evAt_unit_ne_init ev).elim
  | own _ _ _ _ => simp [hn, Prog.evAt, h, Event.mapE] at ev

theorem init_at (ex : P.Executes issued G) (l : Loc) : ∃ e, G.ev e = .init l (P.init l) := by
  obtain ⟨name, _, hsurj, hev, _⟩ := ex
  obtain ⟨e, he⟩ := hsurj (.init l) rfl
  refine ⟨e, ?_⟩
  have ev := hev e
  cases h : G.ev e <;> simp [he, Prog.evAt, h, Event.mapE] at ev
  rw [← ev.1, ← ev.2]

theorem init_unique (ex : P.Executes issued G) {a b : E} {l : Loc} {v w : Val}
    (ha : G.ev a = .init l v) (hb : G.ev b = .init l w) : a = b := by
  obtain ⟨name, hinj, _, hev, _⟩ := ex
  have key : ∀ {c : E} {v}, G.ev c = .init l v → name c = .init l := by
    intro c v hc
    have evc := hev c
    cases hn : name c with
    | init u => simp [hn, Prog.evAt, hc, Event.mapE] at evc; rw [evc.1]
    | unit _ _ _ _ => rw [hn, hc] at evc; exact (evAt_unit_ne_init evc).elim
    | own _ _ _ _ => simp [hn, Prog.evAt, hc, Event.mapE] at evc
  exact hinj ((key ha).trans (key hb).symm)

/-- No async units: every event is an initial value or the thread's own. -/
theorem own_or_init (ex : P.Executes issued G)
    (hu : ∀ (t : T) (j : ℕ) (r : StepOut Loc), (issued t)[j]? = some r → r.unit = []) (e : E) :
    (∃ l, G.ev e = .init l (P.init l)) ∨ ∃ t i k o, G.ev e = .own t (t, i) k o := by
  have ex' := ex
  obtain ⟨name, _, _, hev, _⟩ := ex
  have ev := hev e
  cases h : G.ev e with
  | init l v => exact .inl ⟨l, by rw [init_val ex' h]⟩
  | own t r k o =>
    obtain ⟨hr, _⟩ := record_at ex' h
    exact .inr ⟨t, r.2, k, o, by rw [← hr]⟩
  | unit i a =>
    cases hn : name e with
    | init u => simp [hn, Prog.evAt, h, Event.mapE] at ev
    | own _ _ _ _ => simp [hn, Prog.evAt, h, Event.mapE] at ev
    | unit t' j' u' m' =>
      cases hrec : (issued t')[j']? with
      | none => simp [hn, Prog.evAt, hrec] at ev
      | some rec => simp [hn, Prog.evAt, hrec, hu t' j' rec hrec] at ev

end PtxSym
