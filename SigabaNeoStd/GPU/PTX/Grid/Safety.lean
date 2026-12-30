import SigabaNeoStd.GPU.PTX.Grid.Prefix

namespace PtxSym.Grid
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T E : Type} {P : Prog T Nat Nat Loc Reg} {n : ℕ}

namespace Spec

/-- The events of an execution of a prefix of `S.tr`. -/
def Kind (S : Spec P n) (G : Exec (ids T Nat Nat Loc) E) (a : E) : Prop :=
  (∃ l, G.ev a = .init l (P.init l)) ∨
  (∃ t i, G.ev a = .own t (t, i) 0 .exit) ∨
  (∃ t i ls v, G.ev a = .own t (t, i) 0 (.acc ⟨ls, .read .weak .ret (.num v)⟩) ∧
    (S.tr t)[i]? = some (recRead ls v) ∧ (∀ l ∈ ls, Ordinary l ∧ ¬ S.wl l) ∧ v < 2 ^ (8 * ls.length) ∧
      ∀ (j : ℕ) l, ls[j]? = some l → P.init l = .num (bits v (8 * j) 8)) ∨
  (∃ t i ls v, G.ev a = .own t (t, i) 0 (.acc ⟨ls, .write .weak v⟩) ∧
    (S.tr t)[i]? = some (recWrite ls v) ∧ ls.Nodup ∧
    ∀ l ∈ ls, (∃ k off, l = .heap k off ∧ isWritableAllocIdx n k = true) ∧ S.wl l ∧ (S.path t).written l)

section Whole

variable {rs : T → Trace} {G : Exec (ids T Nat Nat Loc) E}

private theorem units_nil (S : Spec P n) (hpre : ∀ t, rs t <+: S.tr t) :
    ∀ (t : T) (j : ℕ) (r : StepOut Loc), (rs t)[j]? = some r → r.unit = [] := by
  intro t j r h
  have h' : (S.tr t)[j]? = some r := by
    obtain ⟨tail, eq⟩ := hpre t
    rw [← eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  rcases S.recs t j r h' with rfl | rfl | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> rfl

theorem agree {S : Spec P n} (hpre : ∀ t, rs t <+: S.tr t)
    {t : T} {i : ℕ} (hi : i < (rs t).length) : (rs t)[i]? = (S.tr t)[i]? := by
  obtain ⟨tail, eq⟩ := hpre t
  rw [← eq, List.getElem?_append_left hi]

theorem kind (S : Spec P n)
    (ex : P.Executes rs G) (hpre : ∀ t, rs t <+: S.tr t) (a : E) : Kind S G a := by
  rcases own_or_init ex (units_nil S hpre) a with ⟨l, h⟩ | ⟨t, i, m, o, h⟩
  · exact .inl ⟨l, h⟩
  · obtain ⟨_, rec, blk, j, hrec, hblk, ho⟩ := record_at ex h
    have htr : (S.tr t)[i]? = some rec := (agree hpre (List.getElem?_eq_some_iff.mp hrec).1).symm.trans hrec
    rcases S.recs t i rec htr with rfl | rfl | ⟨ls, v, rfl, hok⟩ | ⟨ls, v, rfl, hok⟩
    · simp [recPure] at hblk
    · cases m <;> simp [recExit] at hblk
      subst hblk; cases j <;> simp at ho; subst ho; exact .inr (.inl ⟨t, i, h⟩)
    · cases m <;> simp [recRead] at hblk
      subst hblk; cases j <;> simp at ho; subst ho; exact .inr (.inr (.inl ⟨t, i, ls, v, h, htr, hok⟩))
    · cases m <;> simp [recWrite] at hblk
      subst hblk; cases j <;> simp at ho; subst ho; exact .inr (.inr (.inr ⟨t, i, ls, v, h, htr, hok⟩))

theorem write_of_kind {S : Spec P n}
    (kind : ∀ a, Kind S G a) {a : E} (wr : G.Writes a) :
    (∃ l, G.ev a = .init l (P.init l)) ∨
    (∃ t i ls v, G.ev a = .own t (t, i) 0 (.acc ⟨ls, .write .weak v⟩) ∧
      (S.tr t)[i]? = some (recWrite ls v) ∧ ls.Nodup ∧
      ∀ l ∈ ls, (∃ k off, l = .heap k off ∧ isWritableAllocIdx n k = true) ∧ S.wl l ∧ (S.path t).written l) := by
  rcases kind a with h | ⟨t, i, h⟩ | ⟨t, i, ls, v, h, _, _⟩ | h
  · exact .inl h
  · simp [Writes, h, acc?] at wr
  · simp [Writes, h, acc?, Op.mapR, Op.writes] at wr
  · exact .inr h

/-- Every admitted execution of a prefix of `S.tr` is fault-free and preserves read-only allocations. -/
theorem no_faults (S : Spec P n)
    (ex : P.Executes rs G) (adm : G.Admitted) (hpre : ∀ t, rs t <+: S.tr t) :
    ¬ G.Wrong ∧ ¬ G.Faulty ∧ PreservesReadOnly n G := by
  have kind := kind S ex hpre
  have hsp : G.space = P.space := by obtain ⟨_, _, _, _, _, _, _, h, _⟩ := ex; exact h
  have hspace : ∀ l, Ordinary l → G.space l ≠ .shared ∧ G.space l ≠ .tmem := fun l hl => by
    rw [hsp]; exact S.space_ok l hl
  have hissue : ∀ a, G.issueOf a = none := fun a => by
    rcases kind a with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;>
      simp [issueOf, h]
  have hro : PreservesReadOnly n G := by
    intro w l hwr hni hIn
    rcases write_of_kind kind hwr with ⟨u, hu⟩ | ⟨t, i, ls, v, hw, _, _, hok⟩
    · exact (hni ⟨u, P.init u, hu⟩).elim
    · obtain ⟨k, off, rfl, hk⟩ := (hok l (by simpa [In, fp, hw, Ev.fp] using hIn)).1
      exact hk
  have hwrong : ¬ G.Wrong := by
    rintro (race | ⟨a, _, w, l, rf, eq⟩ | ⟨a, mb, _⟩ | invalid | ⟨a, _, nc, _⟩ | ⟨i, w, _, _, _, hi, _⟩)
    · obtain ⟨l, a, b, wa, _, na, nb, la, lb, _, hatom, _, _⟩ := race
      rcases write_of_kind kind wa with ⟨u, hu⟩ | ⟨t, i₁, ls₁, v₁, ha, htr₁, _⟩
      · exact na ⟨u, P.init u, hu⟩
      have ha' : l ∈ ls₁ := by simpa [In, fp, ha, Ev.fp] using la
      rcases kind b with ⟨u, hu⟩ | ⟨_, _, hb⟩ | ⟨_, _, ls₂, _, hb, _, hlo, _⟩ |
          ⟨u, i₂, ls₂, v₂, hb, htr₂, _⟩
      · exact nb ⟨u, P.init u, hu⟩
      · simp [In, fp, hb, Ev.fp] at lb
      · exact (hlo _ (by simpa [In, fp, hb, Ev.fp] using lb)).2 (S.writing htr₁ ha').1
      · have hb' : l ∈ ls₂ := by simpa [In, fp, hb, Ev.fp] using lb
        obtain ⟨rfl, rfl⟩ := S.unique_store htr₁ htr₂ ha' hb'
        rw [htr₁] at htr₂; cases htr₂
        exact hatom (.inl ⟨.inl ⟨t, (t, i₁), 0, _, (t, i₁), 0, _, ha, hb⟩,
          by simp [proxy, ha, hb], fun _ _ => by simp [SameFp, In, fp, ha, hb]⟩)
    · obtain ⟨wr, rd, mem, ma⟩ := adm.wf.rf_wf w l a rf
      rcases kind a with ⟨_, ha⟩ | ⟨_, _, ha⟩ | ⟨_, i, ls, v, ha, htr, hlo, _, hm⟩ |
          ⟨_, _, _, _, ha, _⟩ <;> simp [Reads, acc?, ha, Op.mapR, Op.reads] at rd
      have hl : l ∈ ls := by simpa [In, fp, ha, Ev.fp] using ma
      obtain ⟨j, hjl, hj⟩ := List.getElem_of_mem hl
      rcases write_of_kind kind wr with ⟨u, hw⟩ | ⟨_, _, _, _, hw, _, _, hls⟩
      · obtain rfl : l = u := by simpa [In, fp, hw] using mem
        simp [wv, hw, hm j l (by rw [List.getElem?_eq_getElem hjl, hj])] at eq
      · exact (hlo l hl).2 (hls l (by simpa [In, fp, hw, Ev.fp] using mem)).2.1
    · rcases kind a with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;>
        simp [mbUpdate, upd?, acc?, h, Op.mapR] at mb
    · rcases invalid with ⟨a, u, hu, _⟩ | ⟨a, b, co, _, obj, _⟩ | ⟨a, _, strong', _⟩
      · rcases kind a with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;>
          simp [acc?, h, Op.mapR] at hu <;> subst u <;> contradiction
      · obtain ⟨wa, wb, l, la, lb⟩ := adm.wf.co_wf _ _ co
        rcases write_of_kind kind wa with ⟨u, ha⟩ | ⟨_, _, _, _, ha, _⟩
        · simp [In, fp, ha] at la; subst u
          rcases write_of_kind kind wb with ⟨u, hb⟩ | ⟨_, _, ls₂, _, hb, _, _, hok₂⟩
          · exact adm.wf.co_irrefl a (adm.wf.co_trans _ _ _ co
              (adm.wf.co_init b a ⟨_, _, hb⟩ wa ⟨l, lb, by simp [In, fp, ha]⟩
                (by rintro rfl; exact adm.wf.co_irrefl _ co))
              ⟨l, by simp [In, fp, ha], by simp [In, fp, ha]⟩)
          · obtain ⟨k, off, rfl, _⟩ := (hok₂ l (by simpa [In, fp, hb, Ev.fp] using lb)).1
            simp [wv, ha, (S.init_ok _).2 (.inl ⟨k, off, rfl⟩)] at obj
        · simp [wv, acc?, ha, Op.mapR, Val.obj] at obj
      · rcases kind a with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;>
          simp [strong, scope?, acc?, h, Op.mapR, Op.scope?] at strong'
    · rcases kind a with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;>
        simp [IsNc, h] at nc
    · simp [hissue] at hi
  refine ⟨hwrong, ?_, hro⟩
  rintro (bad | ⟨a, l, remote, _⟩ | ⟨a, owed, _⟩)
  · exact hwrong bad
  · rcases remote with ⟨_, mem, sp, ne⟩ | ⟨_, i, _, hi, _⟩
    · rcases kind a with ⟨u, ha⟩ | ⟨_, _, ha⟩ | ⟨_, _, ls, _, ha, _, hok, _⟩ | ⟨_, _, ls, _, ha, _, _, hok⟩ <;>
        simp [In, fp, ha, Ev.fp] at mem
      · subst u; simp [originCta, ctaOf, thOf, ha] at ne
      · exact sp.elim (hspace l (hok l mem).1).1 (hspace l (hok l mem).1).2
      · obtain ⟨k, off, rfl, _⟩ := (hok l mem).1
        exact sp.elim (hspace _ (.inl ⟨k, off, rfl⟩)).1 (hspace _ (.inl ⟨k, off, rfl⟩)).2
    · simp [hissue] at hi
  · rcases kind a with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;>
      simp only [wv, h, acc?, Op.mapR, (S.init_ok _).1] at owed <;> contradiction

end Whole

private theorem no_blocks_of_run (S : Spec P n) {t : T}
    {s0 s1 : TState Reg} {rs : Trace} (hr : Run (P.env t) s0 rs s1) :
    ∀ (j : ℕ) (r : StepOut Loc), rs[j]? = some r →
      r.unit = [] ∧ ∀ b ∈ r.own, ∀ o ∈ b, (match o with | .acc a => a.op.blocks = false | _ => True) := by
  induction rs generalizing s0 with
  | nil => intro j r h; cases h
  | cons a as ih =>
    obtain ⟨z, hstep, hrest⟩ := hr
    intro j r h
    cases j with
    | zero => simp at h; subst h; exact no_blocks_of_bodyIsSimple (S.simple t) _ _ _ hstep
    | succ j => exact ih hrest j r h

theorem safe [Finite T] (S : Spec P n) : Safe P := by
  classical
  let _ := Fintype.ofFinite T
  refine ⟨⟨Finset.univ.sup (fun t => (S.tr t).length), ?_⟩, ?_⟩
  · intro rs hi E G ex adm ord
    have hp := S.prefixes hi ex adm ord
    obtain ⟨hw, hf, _⟩ := S.no_faults ex adm hp
    refine ⟨fun t => (hp t).length_le.trans (Finset.le_sup
      (f := fun u => (S.tr u).length) (Finset.mem_univ t)), hw, hf, ?_⟩
    rintro pre hpre ⟨t, s, hrun, hnot, hnone⟩
    obtain ⟨h, heq⟩ := S.replay_prefix hi ex adm ord (run_later hrun) (hpre t)
    subst s
    rcases (h.length_le).eq_or_lt with e | e
    · rw [e] at hnot
      exact hnot (S.end_exited t).1
    · exact hnone _ _ ((S.path t).seg.step_valid _ e)
  · rintro ⟨rs, _, E, G, _, ex, hang, run⟩
    obtain ⟨e, th, nd⟩ := hang.2.2.2.2.1
    obtain ⟨b, ⟨_, bl, _⟩, _⟩ := hang.2.2.2.1 e th nd
    obtain ⟨name, _, _, hev, _⟩ := ex
    specialize hev b
    cases hn : name b with
    | init _ =>
      cases he : G.ev b <;> simp [hn, Prog.evAt, he, Event.mapE] at hev
      simp [blocks, acc?, he] at bl
    | unit t i u j =>
      obtain ⟨s, hr, _⟩ := run t
      have hnb := S.no_blocks_of_run hr
      cases hrec : (rs t)[i]? with
      | none => simp [hn, Prog.evAt, hrec] at hev
      | some rec =>
        have hu0 := (hnb i rec hrec).1
        simp [hn, Prog.evAt, hrec, hu0] at hev
    | own t i k j =>
      obtain ⟨s, hr, _⟩ := run t
      have hnb := S.no_blocks_of_run hr
      cases he : G.ev b <;> simp [hn, Prog.evAt, he, Event.mapE] at hev
      rename_i o
      obtain ⟨hit, _, _, _⟩ := hev
      simp [ownAt, Option.bind_eq_some_iff] at hit
      obtain ⟨rec, hrec, blk, hblk, ho⟩ := hit
      have hblk_mem : blk ∈ rec.own := List.mem_of_getElem? hblk
      have ho_mem : o ∈ blk := List.mem_of_getElem? ho
      have hok := (hnb i rec hrec).2 blk hblk_mem o ho_mem
      cases o with
      | acc a =>
        rcases a with ⟨fp, op⟩
        cases op with
        | read _ u _ => cases u <;> simp [blocks, acc?, he, Op.mapR, Op.blocks, Option.any] at hok bl
        | rmw _ _ u _ =>
          cases u with
          | none => simp [blocks, acc?, he, Op.mapR, Op.blocks, Option.any] at bl
          | some u => cases u <;> simp [blocks, acc?, he, Op.mapR, Op.blocks, Option.any] at hok bl
        | _ => simp [blocks, acc?, he, Op.mapR, Op.blocks, Option.any] at bl
      | exit => simp [blocks, acc?, he] at bl
      | fence _ => simp [blocks, acc?, he] at bl
      | commitGroup _ => simp [blocks, acc?, he] at bl
      | asyncWait _ => simp [blocks, acc?, he] at bl
      | issue _ => simp [blocks, acc?, he] at bl
      | meet _ _ _ => simp [blocks, acc?, he] at bl

end Spec

end PtxSym.Grid
