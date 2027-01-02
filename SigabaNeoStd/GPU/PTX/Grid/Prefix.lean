import SigabaNeoStd.GPU.PTX.Grid.Path
import SigabaNeoStd.GPU.PTX.Grid.Order

namespace PtxSym.Grid
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T E : Type} {P : Prog T Nat Nat Loc Reg} {n : ℕ}

/-- Lachesis permits later effects after a first invalid step. Include them
when proving that no step can be invalid. -/
abbrev Next (env : Env Reg Loc) (a : TState Reg) (r : StepOut Loc) (b : TState Reg) :=
  Valid env a r b ∨ Prog.NoStep env a ∧ r = ⟨[], []⟩ ∧ Prog.Past env a b

theorem run_next {env : Env Reg Loc} {s u : TState Reg} {rs tail : Trace}
    (hr : Run env s rs u) (ht : Prog.Later env u tail) : Prog.Later env s (rs ++ tail) := by
  induction rs generalizing s with
  | nil => cases hr; exact ht
  | cons a as ih =>
    obtain ⟨v, hv, hrest⟩ := hr
    obtain ⟨z, hz⟩ := ih hrest
    exact ⟨z, v, .inl hv, hz⟩

theorem run_later {env : Env Reg Loc} {s u : TState Reg} {rs : Trace}
    (hr : Run env s rs u) : RunBy (Next env) s rs u := by
  induction rs generalizing s with
  | nil => exact hr
  | cons a as ih =>
    obtain ⟨v, hv, hrest⟩ := hr
    exact ⟨v, .inl hv, ih hrest⟩

theorem issued_of_runs {rs : T → Trace} (runs : P.Runs rs) : Issued P rs := by
  intro t
  obtain ⟨z, h⟩ := runs.1 t
  exact ⟨z, run_later h⟩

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

theorem bits_lt (v j : ℕ) : bits v j 8 < 256 := Nat.mod_lt _ (by decide)

private theorem no_units_of_runBy {R : TState Reg → StepOut Loc → TState Reg → Prop}
    (hR : ∀ a (r : StepOut Loc) b, R a r b → r.unit = [])
    {s0 s1 : TState Reg} {rs : Trace} (hr : RunBy R s0 rs s1) :
    ∀ (j : ℕ) (r : StepOut Loc), rs[j]? = some r → r.unit = [] := by
  induction rs generalizing s0 with
  | nil => intro j r h; cases h
  | cons a as ih =>
    obtain ⟨z, hstep, hrest⟩ := hr
    intro j r h
    cases j with
    | zero => simp at h; subst h; exact hR _ _ _ hstep
    | succ j => exact ih hrest j r h

namespace Spec

variable {rs : T → Trace} {G : Exec (ids T Nat Nat Loc) E}

private theorem no_units (S : Spec P n) (hi : Issued P rs) :
    ∀ (t : T) (j : ℕ) (r : StepOut Loc), (rs t)[j]? = some r → r.unit = [] := by
  intro t
  obtain ⟨s, h⟩ := hi t
  apply no_units_of_runBy _ h
  intro a r b h
  rcases h with hv | ⟨_, rfl, _⟩
  · exact (no_blocks_of_bodyIsSimple (S.simple t) a r b hv).1
  · rfl

/-- Replay a prefix. The only information needed from other lanes concerns
the origins of bytes read within that prefix. -/
private theorem replay (S : Spec P n) (ex : P.Executes rs G) (adm : G.Admitted)
    {t : T} {r : Trace} {s : TState Reg}
    (hrun : RunBy (Next (P.env t)) (P.env t).start r s)
    (hpre : r <+: rs t) (m : ℕ) (hbound : m ≤ r.length)
    (hsource : ∀ i < m, ∀ w l er o, G.ev er = .own t (t, i) 0 o →
      G.rf w l er → G.IsInit w ∨ S.wl l) :
    RunBy (Next (P.env t)) (S.st t m) (r.drop m) s ∧
    m ≤ (S.tr t).length ∧ r.take m = (S.tr t).take m := by
  have hsp : G.space = P.space := by obtain ⟨_, _, _, _, _, _, _, h, _⟩ := ex; exact h
  induction m with
  | zero =>
    rw [st, (S.path t).seg.st_zero]
    exact ⟨hrun, Nat.zero_le _, rfl⟩
  | succ k ih =>
    obtain ⟨hdrop, hkle, hteq⟩ := ih (by omega) (fun i hi => hsource i (by omega))
    rw [List.drop_eq_getElem_cons (by omega)] at hdrop
    obtain ⟨sk1, hstep, hdrop1⟩ := hdrop
    have hklt : k < (S.tr t).length := by
      by_contra hge
      have heq : k = (S.tr t).length := by omega
      rw [congrArg (S.st t) heq] at hstep
      rcases hstep with h | ⟨h, _⟩
      · exact (S.end_exited t).2 _ _ h
      · exact h.1 (S.end_exited t).1
    have hvld : Valid (P.env t) (S.st t k) r[k] sk1 := by
      rcases hstep with h | ⟨h, _⟩
      · exact h
      · exact (h.2 _ _ ((S.path t).seg.step_valid k hklt)).elim
    have hdet := (S.path t).seg.step_det k hklt _ _ hvld
    change (match (S.tr t)[k]'hklt with
      | ⟨[[.acc ⟨ls, .read .weak .ret (.num v)⟩]], []⟩ =>
        ∃ rv : Val, r[k] = ⟨[[.acc ⟨ls, .read .weak .ret rv⟩]], []⟩ ∧ (rv = .num v → sk1 = S.st t (k + 1))
      | rec => r[k] = rec ∧ sk1 = S.st t (k + 1)) at hdet
    have hrec_eq : r[k] = (S.tr t)[k]'hklt ∧ sk1 = S.st t (k + 1) := by
      have htri : (S.tr t)[k]? = some ((S.tr t)[k]'hklt) := List.getElem?_eq_getElem hklt
      rcases S.recs t k _ htri with h | h | ⟨ls, v, h, hord, hv, hm⟩ | ⟨ls, v, h, _, _⟩
      · rw [h] at hdet; exact ⟨hdet.1.trans h.symm, hdet.2⟩
      · rw [h] at hdet; exact ⟨hdet.1.trans h.symm, hdet.2⟩
      · rw [h] at hdet
        obtain ⟨rv, hrk, hst_eq⟩ := hdet
        have hiss_k : (rs t)[k]? = some ⟨[[.acc ⟨ls, .read .weak .ret rv⟩]], []⟩ := by
          obtain ⟨tail, heq⟩ := hpre
          rw [← heq, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), hrk]
        obtain ⟨er, her⟩ := event_at ex hiss_k
        have her_rd : G.Reads er := by simp [Reads, acc?, her, Op.mapR, Op.reads]
        have her_fp : G.fp er = ls := by simp [fp, her, Ev.fp]
        have her_rv : G.rv er = rv := by simp [Exec.rv, acc?, her, Op.mapR, Op.rv?]
        have hrd : ∀ (j : ℕ) l w, ls[j]? = some l → G.rf w l er →
            (∃ n, G.wv w = .num n) ∧ ∃ idx, (G.fp w)[idx]? = some l ∧
              (G.wv w).part 8 idx = some (bits v (8 * j) 8) := by
          intro j l w hj hrf
          rcases hsource k (by omega) w l er _ her hrf with ⟨l', v', hw⟩ | hw
          · have hmem := (adm.wf.rf_wf w l er hrf).2.2.1
            obtain rfl : l = l' := by simpa [In, fp, hw] using hmem
            have hi := (init_val ex hw).trans (hm j l hj)
            refine ⟨⟨bits v (8*j) 8, by simp only [wv, hw, hi]⟩, 0, by simp [fp, hw], ?_⟩
            simp only [wv, hw, hi, Val.part, Nat.mul_zero, bits, pow_zero, Nat.div_one, Nat.mod_mod]
          · exact ((hord l (List.mem_of_getElem? hj)).2 hw).elim
        have hrv_wf := adm.wf.rv_wf er her_rd
        rw [her_fp, her_rv] at hrv_wf
        rcases hrv_wf with ⟨hobj, w, l, hrf, hwv⟩ | ⟨⟨v', hrv_eq, hv'lt_sum⟩, hparts⟩
        · exfalso
          have hl_mem : l ∈ ls := by
            have := (adm.wf.rf_wf w l er hrf).2.2.2; simpa [In, her_fp] using this
          obtain ⟨j, hjl, hj⟩ := List.getElem_of_mem hl_mem
          obtain ⟨⟨n, hn⟩, _⟩ := hrd j l w (by rw [List.getElem?_eq_getElem hjl, hj]) hrf
          rw [hwv, hn] at hobj; cases hobj
        · subst hrv_eq
          have hsum8 : (ls.map fun l => (G.space l).bits).sum = 8 * ls.length :=
            sum_eight ls _ (fun l hl => by rw [hsp]; exact space_bits (S.space_ok l (hord l hl).1).2)
          have hv_eq : v' = v := by
            apply eq_of_bits_eight (hsum8 ▸ hv'lt_sum) hv
            intro j hj
            have hlsj : ls[j]? = some (ls[j]'hj) := List.getElem?_eq_getElem hj
            obtain ⟨w, hrf⟩ := adm.wf.rf_total er ls[j] her_rd (by simp [In, her_fp])
            obtain ⟨_, idx, hidx, hpart⟩ := hrd j _ w hlsj hrf
            have hb8 : (G.space ls[j]).bits = 8 := by rw [hsp]; exact space_bits (S.space_ok _ (hord _ (List.getElem_mem hj)).1).2
            have := (hparts w _ hrf).2 j idx (bits v (8 * j) 8) hlsj hidx (by rw [hb8]; exact hpart)
            simpa only [hb8, Val.part, Option.some.injEq] using this
          subst hv_eq
          exact ⟨hrk.trans h.symm, hst_eq rfl⟩
      · rw [h] at hdet; exact ⟨hdet.1.trans h.symm, hdet.2⟩
    refine ⟨hrec_eq.2 ▸ hdrop1, hklt, ?_⟩
    rw [List.take_succ_eq_append_getElem (by omega), List.take_succ_eq_append_getElem hklt,
        hteq, hrec_eq.1]

/-- No speculative cycles. A non-initial source must be an earlier
store. Induction on its rank shows that all stores stay in the write set. -/
private theorem sources (S : Spec P n) (hi : Issued P rs) (ex : P.Executes rs G)
    (adm : G.Admitted) (ord : Grounded G) :
    ∀ w l, G.Writes w → G.In w l → G.IsInit w ∨ S.wl l := by
  obtain ⟨time, mono, order⟩ := ord
  have hu := S.no_units hi
  have stores : ∀ (t : T) (i k : ℕ) (o : Ev Loc) (w : E) (l : Loc),
      G.ev w = .own t (t, i) k o → G.Writes w → G.In w l → S.wl l := by
    intro t i
    induction htime : time t i using Nat.strong_induction_on generalizing t i with
    | ind r ih =>
      intro k o w l hw hwr hin
      obtain ⟨_, rec, blk, j, hj, hb, ho⟩ := record_at ex hw
      have hlen : i < (rs t).length := (List.getElem?_eq_some_iff.mp hj).1
      obtain ⟨s, hrun⟩ := hi t
      have hsrc : ∀ a < i + 1, ∀ x y e p, G.ev e = .own t (t, a) 0 p →
          G.rf x y e → G.IsInit x ∨ S.wl y := by
        intro a ha x y e p he hrf
        rcases own_or_init ex hu x with ⟨u, hu⟩ | ⟨u, b, m, z, hx⟩
        · exact .inl ⟨_, _, hu⟩
        · have hlt := order _ _ _ hrf _ _ _ _ _ _ _ _ hx he
          have hlt' := lt_of_lt_of_le hlt ((mono t).monotone (show a ≤ i by omega))
          obtain ⟨hw', _, hin', _⟩ := adm.wf.rf_wf _ _ _ hrf
          exact .inr (ih _ (htime ▸ hlt') u b rfl m z x y hx hw' hin')
      obtain ⟨_, _, ht⟩ := S.replay ex adm hrun (List.prefix_refl _) (i+1) hlen hsrc
      have he := congrArg (·[i]?) ht
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at he
      have hrec : (S.tr t)[i]? = some rec := he.symm.trans hj
      rcases S.recs t i rec hrec with rfl | rfl | ⟨ls, v, rfl, _⟩ | ⟨ls, v, rfl, _, hls⟩
      · simp [recPure] at hb
      · cases k <;> simp [recExit] at hb
        subst hb; cases j <;> simp at ho; subst ho; simp [Writes, hw, acc?] at hwr
      · cases k <;> simp [recRead] at hb
        subst hb; cases j <;> simp at ho; subst ho
        simp [Writes, hw, acc?, Op.mapR, Op.writes] at hwr
      · cases k <;> simp [recWrite] at hb
        subst hb; cases j <;> simp at ho; subst ho
        exact (hls l (by simpa [In, fp, hw, Ev.fp] using hin)).2.1
  intro w l hw hl
  rcases own_or_init ex hu w with ⟨u, h⟩ | ⟨t, i, k, o, h⟩
  · exact .inl ⟨_, _, h⟩
  · exact .inr (stores t i k o w l h hw hl)

theorem replay_prefix (S : Spec P n) (hi : Issued P rs) (ex : P.Executes rs G)
    (adm : G.Admitted) (ord : Grounded G) {t : T} {r : Trace} {s : TState Reg}
    (hrun : RunBy (Next (P.env t)) (P.env t).start r s) (hpre : r <+: rs t) :
    r <+: S.tr t ∧ s = S.st t r.length := by
  have src := S.sources hi ex adm ord
  obtain ⟨hd, hl, ht⟩ := S.replay ex adm hrun hpre r.length le_rfl
    (fun _ _ w l er _ _ h => src w l (adm.wf.rf_wf w l er h).1 (adm.wf.rf_wf w l er h).2.2.1)
  rw [List.take_length] at ht
  rw [List.drop_length] at hd
  exact ⟨⟨(S.tr t).drop r.length, by rw [ht, List.length_take, Nat.min_eq_left hl,
    List.take_append_drop]⟩, hd⟩

theorem prefixes (S : Spec P n) (hi : Issued P rs) (ex : P.Executes rs G)
    (adm : G.Admitted) (ord : Grounded G) : ∀ t, rs t <+: S.tr t := by
  intro t
  obtain ⟨s, h⟩ := hi t
  exact (S.replay_prefix hi ex adm ord h (List.prefix_refl _)).1

end Spec

end PtxSym.Grid
