import SigabaNeoStd.GPU.PTX.Exec

namespace PtxSym.Grid
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T E : Type} {P : Prog T Nat Nat Loc Reg} {n : ℕ}

/-- Restrict the thread index of the proof of individual steps. The environment
(including special registers), heap and CTA are those of the real launch. -/
def lane (P : Prog T Nat Nat Loc Reg) (t : T) : Prog Unit Nat Nat Loc Reg where
  env := fun _ => P.env t
  cta := fun _ => P.cta t
  clu := P.clu
  init := P.init
  space := P.space
  home := P.home
  answer := P.answer

structure Path (P : Prog T Nat Nat Loc Reg) (n : ℕ) (wl : Loc → Prop) (t : T) where
  written : Loc → Prop
  final : TState Reg
  seg : PtxSeg (lane P t) n wl (P.env t).start final written
  ended : final.pc = (P.env t).code.length

/-- A data-parallel grid. Each lane has a checked instruction trace. Loads
avoid the entire grid's write set and a byte has at most one writer. -/
structure Spec (P : Prog T Nat Nat Loc Reg) (n : ℕ) where
  wl : Loc → Prop
  path : ∀ t, Path P n wl t
  disjoint : ∀ t u l, (path t).written l → (path u).written l → t = u
  simple : ∀ t, bodyIsSimple (P.env t).code = true
  init_ok : ∀ l, (P.init l).owed = false ∧ (Ordinary l → (P.init l).obj = false)
  space_ok : ∀ l, Ordinary l → P.space l ≠ .shared ∧ P.space l ≠ .tmem

namespace Spec

abbrev tr (S : Spec P n) (t : T) : Trace := (S.path t).seg.tr
abbrev st (S : Spec P n) (t : T) : ℕ → TState Reg := (S.path t).seg.st

theorem end_exited (S : Spec P n) (t : T) :
    Exited (P.env t) (S.st t (S.tr t).length) ∧
    ∀ r s', ¬ Valid (P.env t) (S.st t (S.tr t).length) r s' := by
  apply ptx_end_exited
  rw [st, tr, (S.path t).seg.st_end]
  exact (S.path t).ended

theorem recs (S : Spec P n) (t : T) (i : ℕ) (rec : StepOut Loc)
    (h : (S.tr t)[i]? = some rec) :
    rec = recPure ∨ rec = recExit ∨
    (∃ ls v, rec = recRead ls v ∧ (∀ l ∈ ls, Ordinary l ∧ ¬ S.wl l) ∧ v < 2 ^ (8 * ls.length) ∧
      ∀ (j : ℕ) l, ls[j]? = some l → P.init l = .num (bits v (8 * j) 8)) ∨
    (∃ ls v, rec = recWrite ls v ∧ ls.Nodup ∧
      ∀ l ∈ ls, (∃ k off, l = .heap k off ∧ isWritableAllocIdx n k = true) ∧ S.wl l ∧
        (S.path t).written l) := by
  rcases (S.path t).seg.records_ok i rec h with h' | h' | ⟨ls, v, rfl, hok⟩ | h'
  · exact .inl h'
  · exact .inr (.inl h')
  · exact .inr (.inr (.inl ⟨ls, v, rfl, fun l hl => ⟨(hok l hl).1, (hok l hl).2.1⟩,
      (S.path t).seg.read_vals i ls v h⟩))
  · exact .inr (.inr (.inr h'))

theorem writing (S : Spec P n) {t : T} {i v : ℕ} {ls : List Loc}
    (h : (S.tr t)[i]? = some (recWrite ls v)) {l : Loc} (hl : l ∈ ls) :
    S.wl l ∧ (S.path t).written l := by
  rcases (S.path t).seg.records_ok _ _ h with he | he | ⟨_, _, he, _⟩ | ⟨_, _, he, _, hls⟩
  · cases he
  · cases he
  · cases he
  · cases he
    exact (hls _ hl).2

theorem unique_store (S : Spec P n) {t u : T} {i j v w : ℕ} {ls ms : List Loc}
    (hi : (S.tr t)[i]? = some (recWrite ls v)) (hj : (S.tr u)[j]? = some (recWrite ms w))
    {l : Loc} (hl : l ∈ ls) (hm : l ∈ ms) : t = u ∧ i = j := by
  obtain rfl := S.disjoint t u l (S.writing hi hl).2 (S.writing hj hm).2
  exact ⟨rfl, Classical.byContradiction fun h => (S.path t).seg.no_dup_write i j ls v ms w hi hj h l hl hm⟩

private theorem run_full (S : Spec P n) (t : T) :
    Run (P.env t) (P.env t).start (S.tr t) (S.st t (S.tr t).length) := by
  have hdrop : ∀ k ≤ (S.tr t).length, Run (P.env t) (S.st t k) ((S.tr t).drop k) (S.st t (S.tr t).length) := by
    intro k hk
    induction hrem : (S.tr t).length - k generalizing k with
    | zero =>
      have heq : k = (S.tr t).length := by omega
      subst heq; rw [List.drop_length]; rfl
    | succ r ih =>
      have hlt : k < (S.tr t).length := by omega
      rw [List.drop_eq_getElem_cons hlt]
      exact ⟨S.st t (k + 1), (S.path t).seg.step_valid k hlt, ih (k + 1) (by omega) (by omega)⟩
  simpa [st, (S.path t).seg.st_zero] using hdrop 0 (Nat.zero_le _)


theorem complete_runs (S : Spec P n) : P.Complete S.tr ∧ P.Runs S.tr := by
  refine ⟨fun t => ⟨_, S.run_full t, .inl (S.end_exited t).1⟩,
    fun t => ⟨_, S.run_full t⟩, ?_, ?_, ?_⟩
  · intro t i k j l x ins hown
    cases h : (S.tr t)[i]? with
    | none => simp [ownAt, h] at hown
    | some rec =>
      rcases S.recs t i rec h with rfl | rfl | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;>
        cases k <;> cases j <;> simp [ownAt, h, recPure, recExit, recRead, recWrite] at hown
  · intro t i j r hown
    cases h : (S.tr t)[i]? with
    | none => simp [ownAt, h] at hown
    | some rec =>
      rcases S.recs t i rec h with rfl | rfl | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;>
        cases j <;> simp [ownAt, h, recPure, recExit, recRead, recWrite] at hown
  · rintro t i c ⟨r, j, eq, _⟩
    cases h : (S.tr t)[i]? with
    | none => simp [ownAt, h] at eq
    | some rec =>
      rcases S.recs t i rec h with rfl | rfl | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;>
        cases j <;> simp [ownAt, h, recPure, recExit, recRead, recWrite] at eq


end Spec

end PtxSym.Grid
