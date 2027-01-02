import SigabaNeoStd.GPU.PTX.Grid.Safety

namespace PtxSym.Grid
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T E : Type} {P : Prog T Nat Nat Loc Reg} {n : ℕ}

namespace Spec

variable {rs : T → Trace} {G : Exec (ids T Nat Nat Loc) E}

theorem no_write_read (S : Spec P n) (ex : P.Executes rs G)
    (hp : ∀ t, rs t <+: S.tr t)
    {a b : E} (wa : G.Writes a) (na : ¬ G.IsInit a) (rb : G.Reads b)
    {l : Loc} (la : G.In a l) (lb : G.In b l) : False := by
  have kind := S.kind ex hp
  rcases write_of_kind kind wa with ⟨u, hu⟩ | ⟨_, _, _, _, ha, _, _, hok⟩
  · exact na ⟨_, _, hu⟩
  have hw : S.wl l := (hok _ (by simpa [In, fp, ha, Ev.fp] using la)).2.1
  rcases kind b with ⟨_, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, ls, _, hb, _, hlo, _⟩ |
      ⟨_, _, _, _, hb, _⟩ <;> simp [Reads, acc?, hb, Op.mapR, Op.reads] at rb
  exact (hlo l (by simpa [In, fp, hb, Ev.fp] using lb)).2 hw

theorem unique_write (S : Spec P n) (ex : P.Executes rs G)
    (hp : ∀ t, rs t <+: S.tr t)
    {a b : E} (wa : G.Writes a) (na : ¬ G.IsInit a) (wb : G.Writes b) (nb : ¬ G.IsInit b)
    {l : Loc} (la : G.In a l) (lb : G.In b l) : a = b := by
  have kind := S.kind ex hp
  rcases write_of_kind kind wa with ⟨u, hu⟩ | ⟨t, i, ls, v, ha, h1, _⟩
  · exact (na ⟨_, _, hu⟩).elim
  rcases write_of_kind kind wb with ⟨u, hu⟩ | ⟨u, j, ms, w, hb, h2, _⟩
  · exact (nb ⟨_, _, hu⟩).elim
  obtain ⟨rfl, rfl⟩ := S.unique_store (l := l) h1 h2
    (by simpa [In, fp, ha, Ev.fp] using la) (by simpa [In, fp, hb, Ev.fp] using lb)
  obtain ⟨_, _, _, _, hrec, _⟩ := record_at ex ha
  have he : (rs t)[i]? = some (recWrite ls v) :=
    (agree hp (List.getElem?_eq_some_iff.mp hrec).1).trans h1
  exact event_unique ex he ha hb

/-- An initial event for every location, and one event for each nonempty
record, indexed by its original lane and instruction position. -/
def WitnessEv (S : Spec P n) : Type :=
  Loc ⊕ { p : T × ℕ // (ownAt S.tr p.1 p.2 0 0).isSome }

def rank (S : Spec P n) : WitnessEv S → ℕ
  | .inl _ => 0
  | .inr i => i.val.2 + 1

def events (S : Spec P n) : Exec (ids T Nat Nat Loc) (S.WitnessEv) where
  ev := fun
    | .inl l => .init l (P.init l)
    | .inr ⟨p, h⟩ => .own p.1 p 0 ((ownAt S.tr p.1 p.2 0 0).get h)
  ro := fun a b => a.1 = b.1 ∧ a.2 < b.2
  rf := fun _ _ _ => False
  co := fun _ _ => False
  sc := fun _ _ => False
  cta := P.cta
  clu := P.clu
  space := P.space
  home := P.home
  answer := P.answer

/-- Every read observes initial memory. Each byte's only possible
non-initial writer follows its own initialization in coherence. -/
def witness (S : Spec P n) : Exec (ids T Nat Nat Loc) S.WitnessEv :=
  { S.events with
    rf := fun a l b => a = .inl l ∧ S.events.Reads b ∧ S.events.In b l
    co := fun a b => S.events.IsInit a ∧ ¬ S.events.IsInit b ∧
      S.events.Writes b ∧ S.events.Overlap a b }

theorem witness_exec (S : Spec P n) :
    P.Executes S.tr S.witness := by
  let name : WitnessEv S → Name T Loc := fun
    | .inl l => .init l
    | .inr ⟨⟨t,i⟩, _⟩ => .own t i 0 0
  refine ⟨name, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro (l₁ | ⟨⟨t₁,i₁⟩, h₁⟩) (l₂ | ⟨⟨t₂,i₂⟩, h₂⟩) heq
    · simp only [name, Name.init.injEq] at heq; rw [heq]
    · simp [name] at heq
    · simp [name] at heq
    · simp only [name, Name.own.injEq] at heq; obtain ⟨rfl, rfl, _, _⟩ := heq; rfl
  · rintro (l | ⟨t, i, k, j⟩ | ⟨t, i, u, j⟩) hne
    · exact ⟨.inl l, rfl⟩
    · cases h : (S.tr t)[i]? with
      | none => simp [Prog.evAt, ownAt, h] at hne
      | some rec =>
        rcases S.recs t i rec h with rfl | rfl | ⟨ls, v, rfl, _⟩ | ⟨ls, v, rfl, _⟩
        · simp [Prog.evAt, ownAt, h, recPure] at hne
        · cases k <;> cases j <;> simp [Prog.evAt, ownAt, h, recExit] at hne
          exact ⟨.inr ⟨(t,i), by simp [ownAt, h, recExit]⟩, rfl⟩
        · cases k <;> cases j <;> simp [Prog.evAt, ownAt, h, recRead] at hne
          exact ⟨.inr ⟨(t,i), by simp [ownAt, h, recRead]⟩, rfl⟩
        · cases k <;> cases j <;> simp [Prog.evAt, ownAt, h, recWrite] at hne
          exact ⟨.inr ⟨(t,i), by simp [ownAt, h, recWrite]⟩, rfl⟩
    · cases h : (S.tr t)[i]? with
      | none => simp [Prog.evAt, h] at hne
      | some rec =>
        rcases S.recs t i rec h with rfl | rfl | ⟨ls, v, rfl, _⟩ | ⟨ls, v, rfl, _⟩ <;>
          simp [Prog.evAt, h, recPure, recExit, recRead, recWrite] at hne
  · rintro (l | ⟨⟨t,i⟩, h⟩)
    · rfl
    · simp only [name, Prog.evAt, witness, events, Event.mapE]
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp h
      simp only [ho, Option.map_some, Option.get_some]

theorem witness_grounded (S : Spec P n) : Grounded S.witness := by
  refine ⟨fun _ i => i, fun _ _ _ h => h, ?_⟩
  rintro w l r ⟨rfl, _⟩ t i k o u j m p hw _
  cases hw

private theorem space_bits {s : Space} (h : s ≠ .tmem) : s.bits = 8 := by
  cases s <;> first | rfl | exact absurd rfl h

private theorem sum_eight {α : Type} (ls : List α) (f : α → ℕ)
    (hf : ∀ x ∈ ls, f x = 8) : (ls.map f).sum = 8 * ls.length := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [hf x List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem x hy))]
    omega


theorem witness_wf (S : Spec P n) : S.witness.WF := by
  let W := S.witness
  have ex := S.witness_exec
  have hkind : ∀ a, Kind S W a := S.kind ex (fun _ => List.prefix_refl _)
  have ini : ∀ {a : S.WitnessEv} {l}, W.IsInit a → W.In a l → a = .inl l := by
    rintro (u | ⟨i, hi⟩) l ⟨x, v, hv⟩ hl
    · apply congrArg Sum.inl
      simpa [W, witness, events, In, fp, eq_comm] using hl
    · cases hv
  change W.WF
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro w l r ⟨rfl, hr, hl⟩
    exact ⟨by simp [Writes, W, witness, events], hr, by simp [In, fp, W, witness, events], hl⟩
  · intro r l hr hl
    exact ⟨.inl l, rfl, hr, hl⟩
  · intro w w' l r h h'
    exact h.1.trans h'.1.symm
  · intro r hrd
    rcases hkind r with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨t, i, ls, v, h, htr, hord, hv, hm⟩ | ⟨_, _, _, _, h, _⟩
    · simp [Reads, acc?, h] at hrd
    · simp [Reads, acc?, h] at hrd
    · right
      have hfp : W.fp r = ls := by simp [fp, h, Ev.fp]
      have hrv : W.rv r = .num v := by simp [rv, acc?, h, Op.mapR, Op.rv?]
      have hsum : (ls.map fun l => (W.space l).bits).sum = 8 * ls.length :=
        sum_eight ls _ fun l hl => space_bits (S.space_ok l (hord l hl).1).2
      rw [hfp, hrv]
      refine ⟨⟨v, rfl, by rw [hsum]; exact hv⟩, ?_⟩
      rintro w l ⟨rfl, _, hl⟩
      have hmem : l ∈ ls := by simpa [In, hfp] using (show W.In r l from hl)
      refine ⟨(S.init_ok _).2 (hord _ hmem).1, ?_⟩
      intro i0 j x hlsi hfpw hpart
      have hbits8 : (W.space l).bits = 8 := space_bits (S.space_ok l (hord l hmem).1).2
      rw [hbits8] at hpart ⊢
      have hj : j = 0 := by
        change [l][j]? = some l at hfpw
        cases j with | zero => rfl | succ _ => simp at hfpw
      subst j
      change (P.init l).part 8 0 = some x at hpart
      rw [hm i0 l hlsi] at hpart
      simp only [Val.part, bits, Nat.mul_zero, pow_zero, Nat.div_one, Nat.mod_mod, Option.some.injEq] at hpart
      exact congrArg some hpart
    · simp [Reads, acc?, h, Op.mapR, Op.reads] at hrd
  · rintro a b ⟨⟨l, v, h⟩, _, hb, ho⟩
    exact ⟨by simp [Writes, show W.ev a = .init l v from h], hb, ho⟩
  · exact fun _ h => h.2.1 h.1
  · exact fun _ _ _ h h' _ => (h.2.1 h'.1).elim
  · rintro a b wa wb ⟨l, la, lb⟩ hne
    by_cases ha : W.IsInit a
    · exact .inl ⟨ha, fun hb => hne ((ini ha la).trans (ini hb lb).symm), wb, l, la, lb⟩
    · right
      exact ⟨Classical.byContradiction (fun hb => hne (S.unique_write ex
        (fun _ => List.prefix_refl _) wa ha wb hb la lb)), ha, wa, l, lb, la⟩
  · rintro a b ha wb ⟨l, la, lb⟩ hne
    exact ⟨ha, fun hb => hne ((ini ha la).trans (ini hb lb).symm), wb, l, la, lb⟩
  · exact fun _ _ h => False.elim h
  · rintro a b ⟨_, _, _, _, h⟩
    rcases hkind a with ⟨_, ha⟩ | ⟨_, _, ha⟩ | ⟨_, _, _, _, ha, _⟩ | ⟨_, _, _, _, ha, _⟩ <;>
      rw [ha] at h <;> cases h

end Spec

end PtxSym.Grid
