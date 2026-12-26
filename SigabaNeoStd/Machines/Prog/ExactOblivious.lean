import SigabaNeoStd.Machines.Prog.Exact
import SigabaNeoStd.Machines.Prog.Serial

/-!
# Data-oblivious programs: exact time determined by word lengths

A program is *length-oblivious* when its exact running time `exactTime p s` and the lengths of
the words it produces depend only on the lengths of the words of `s`, not on their bits. Branching
on a blank tape (`ifBlank`) and loops (whose round count is a word length) are length-oblivious;
branching on a bit (`ifBit`) is length-oblivious when its two branches have the same *skeleton*:
the same program up to the digit operations of `carry` primitives and the bits of `cons`/`snoc`.

`Obl p` is this compositional, syntactic condition. The bit-serial transducers of
`SigabaNeoStd.Machines.Prog.Serial` (`zipP`, `zipW`, hence `addP`, `subP`, `shlP`, `ltP`) satisfy
it: they branch on the bits only to choose which constant bits to shift in.

## Main results

* `Obl.exactTime_eq`: if `Obl p` and `s`, `s'` have words of equal lengths, then
  `exactTime p s = exactTime p s'` (and `run p s`, `run p s'` have words of equal lengths).
* `Obl.exists_exactTime_eq`: then `exactTime p s = F (fun i => (s i).length)` for some `F`.
* `obl_zipW`, `obl_zipP`: the bit-serial transducers are oblivious.
-/

namespace SigabaNeo.Tape

open Cslib

variable {k : ℕ}

/-- The words of `s` and `s'` have equal lengths. -/
def SameLens (s s' : Store k) : Prop := ∀ i, (s i).length = (s' i).length

theorem SameLens.refl (s : Store k) : SameLens s s := fun _ => rfl

theorem SameLens.maxLen_eq {s s' : Store k} (h : SameLens s s') : maxLen s = maxLen s' := by
  simp only [maxLen]
  exact congrArg _ (funext h)

theorem SameLens.update {s s' : Store k} (h : SameLens s s') (i : Fin k) {a b : List Bool}
    (hab : a.length = b.length) : SameLens (Function.update s i a) (Function.update s' i b) := by
  intro t
  by_cases ht : t = i
  · subst ht; simpa using hab
  · simp [ht, h t]

theorem SameLens.tailAt {s s' : Store k} (h : SameLens s s') (i : Fin k) :
    SameLens (tailAt i s) (tailAt i s') :=
  h.update i (by simp [h i])

theorem SameLens.nil_iff {s s' : Store k} (h : SameLens s s') (i : Fin k) :
    s i = [] ↔ s' i = [] := by
  rw [← List.length_eq_zero_iff, h i, List.length_eq_zero_iff]

/-! ### Skeletons -/

/-- The digit operation of a skeleton. -/
def skelOp : DigitOp := fun _ _ _ => (false, false)

namespace Prim

/-- A primitive with its digit operation and constant bit forgotten. -/
def skel : Prim k → Prim k
  | carry _ i j => carry skelOp i j
  | cons i _ => cons i false
  | snoc i _ => snoc i false
  | p => p

theorem pad_eq_of_skel {p q : Prim k} (h : p.skel = q.skel) : p.pad = q.pad := by
  cases p <;> cases q <;> simp_all [skel, pad]

/-- Primitives with the same skeleton change word lengths alike. -/
theorem sameLens_apply {p q : Prim k} (h : p.skel = q.skel) {s s' : Store k}
    (hs : SameLens s s') : SameLens (p.apply s) (q.apply s') := by
  cases p <;> cases q <;> simp only [skel, reduceCtorEq, Prim.carry.injEq, Prim.cons.injEq,
    Prim.snoc.injEq, Prim.clear.injEq, Prim.copy.injEq, Prim.tail.injEq, Prim.pop.injEq,
    Prim.eq.injEq, Prim.consHead.injEq, Prim.snocHead.injEq, true_and, and_true] at h
  all_goals obtain ⟨rfl, rfl, rfl⟩ := h
  all_goals simp only [apply]
  all_goals have hs' : ∀ t, (s t).length = (s' t).length := hs
  all_goals first
    | exact hs.update _ (by simp [hs'])
    | exact (hs.update _ (by simp [hs'])).update _ (by simp [hs'])

end Prim

namespace Prog

/-- A program with its digit operations and constant bits forgotten. -/
def skel : Prog k → Prog k
  | prim p => prim p.skel
  | coin i => coin i
  | seq p q => seq p.skel q.skel
  | ifBlank i p q => ifBlank i p.skel q.skel
  | ifBit i p q => ifBit i p.skel q.skel
  | loop i body => loop i body.skel

/-- **Length-oblivious programs**: every bit branch chooses between programs with the same
skeleton. -/
inductive Obl : Prog k → Prop
  | prim (p : Prim k) : Obl (prim p)
  | coin (i : Fin k) : Obl (coin i)
  | seq {p q : Prog k} : Obl p → Obl q → Obl (seq p q)
  | ifBlank (i : Fin k) {p q : Prog k} : Obl p → Obl q → Obl (ifBlank i p q)
  | ifBit (i : Fin k) {p q : Prog k} : Obl p → Obl q → p.skel = q.skel → Obl (ifBit i p q)
  | loop (i : Fin k) {body : Prog k} : Obl body → Obl (loop i body)

/-- Oblivious programs with the same skeleton, on stores with the same word lengths, take the
same time and produce stores with the same word lengths. -/
theorem Obl.sameLens {p : Prog k} (hp : Obl p) : ∀ {q : Prog k}, Obl q → p.skel = q.skel →
    ∀ {s s' : Store k}, SameLens s s' →
      SameLens (run p s) (run q s') ∧ exactTime p s = exactTime q s' := by
  induction hp with
  | prim p =>
    intro q hq h s s' hs
    cases hq with
    | prim q =>
      simp only [skel, Prog.prim.injEq] at h
      refine ⟨Prim.sameLens_apply h hs, ?_⟩
      simp only [exactTime, hs.maxLen_eq, Prim.pad_eq_of_skel h]
    | _ => simp [skel] at h
  | coin i =>
    intro q hq h s s' hs
    cases hq with
    | coin j =>
      simp only [skel, Prog.coin.injEq] at h
      subst h
      exact ⟨hs.update i rfl, by simp only [exactTime, hs.maxLen_eq]⟩
    | _ => simp [skel] at h
  | seq _ _ ih₁ ih₂ =>
    intro q hq h s s' hs
    cases hq with
    | seq g₁ g₂ =>
      simp only [skel, Prog.seq.injEq] at h
      obtain ⟨l₁, e₁⟩ := ih₁ g₁ h.1 hs
      obtain ⟨l₂, e₂⟩ := ih₂ g₂ h.2 l₁
      exact ⟨l₂, by simp only [exactTime, e₁, e₂]⟩
    | _ => simp [skel] at h
  | ifBlank i _ _ ih₁ ih₂ =>
    intro q hq h s s' hs
    cases hq with
    | ifBlank j g₁ g₂ =>
      simp only [skel, Prog.ifBlank.injEq] at h
      obtain ⟨rfl, e₁, e₂⟩ := h
      simp only [run_ifBlank, exactTime_ifBlank, hs.nil_iff i]
      split_ifs
      · obtain ⟨l, e⟩ := ih₁ g₁ e₁ hs; exact ⟨l, by rw [e]⟩
      · obtain ⟨l, e⟩ := ih₂ g₂ e₂ hs; exact ⟨l, by rw [e]⟩
    | _ => simp [skel] at h
  | ifBit i _ _ e₁₂ ih₁ ih₂ =>
    intro q hq h s s' hs
    cases hq with
    | ifBit j g₁ g₂ f₁₂ =>
      simp only [skel, Prog.ifBit.injEq] at h
      obtain ⟨rfl, e₁, e₂⟩ := h
      simp only [run_ifBit, exactTime_ifBit]
      split_ifs
      · obtain ⟨l, e⟩ := ih₁ g₁ e₁ hs; exact ⟨l, by rw [e]⟩
      · obtain ⟨l, e⟩ := ih₁ g₂ (e₁.trans f₁₂) hs; exact ⟨l, by rw [e]⟩
      · obtain ⟨l, e⟩ := ih₂ g₁ (e₁₂.symm.trans e₁) hs; exact ⟨l, by rw [e]⟩
      · obtain ⟨l, e⟩ := ih₂ g₂ e₂ hs; exact ⟨l, by rw [e]⟩
    | _ => simp [skel] at h
  | @loop i body _ ih =>
    intro q hq h s s' hs
    cases hq with
    | @loop j body' gb =>
      simp only [skel, Prog.loop.injEq] at h
      obtain ⟨rfl, eb⟩ := h
      -- the stores after `m` rounds have the same word lengths
      have hiter : ∀ m, SameLens ((roundStep i body)^[m] s) ((roundStep i body')^[m] s') := by
        intro m
        induction m with
        | zero => exact hs
        | succ m ihm =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact (ih gb eb (ihm.tailAt i)).1
      refine ⟨by rw [run_loop_roundStep, run_loop_roundStep, ← hs i]; exact hiter _, ?_⟩
      rw [exactTime_loop, exactTime_loop, ← hs i]
      simp only [hs.nil_iff i]
      split_ifs
      · rfl
      · congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [(hiter m).maxLen_eq, (ih gb eb ((hiter m).tailAt i)).2]
    | _ => simp [skel] at h

/-- **The exact time of an oblivious program depends only on the word lengths.** -/
theorem Obl.exactTime_eq {p : Prog k} (hp : Obl p) {s s' : Store k} (hs : SameLens s s') :
    exactTime p s = exactTime p s' :=
  (hp.sameLens hp rfl hs).2

/-- The words produced by an oblivious program have lengths determined by the input lengths. -/
theorem Obl.run_sameLens {p : Prog k} (hp : Obl p) {s s' : Store k} (hs : SameLens s s') :
    SameLens (run p s) (run p s') :=
  (hp.sameLens hp rfl hs).1

/-- **The exact time of an oblivious program is a function of the word lengths.** -/
theorem Obl.exists_exactTime_eq {p : Prog k} (hp : Obl p) :
    ∃ F : (Fin k → ℕ) → ℕ, ∀ s, exactTime p s = F (fun i => (s i).length) := by
  classical
  refine ⟨fun ℓ => exactTime p (fun i => List.replicate (ℓ i) false), fun s => ?_⟩
  exact hp.exactTime_eq (fun i => by simp)

/-- A program without bit branches is oblivious. -/
def noBitB : Prog k → Bool
  | prim _ | coin _ => true
  | seq p q => p.noBitB && q.noBitB
  | ifBlank _ p q => p.noBitB && q.noBitB
  | ifBit _ _ _ => false
  | loop _ body => body.noBitB

theorem obl_of_noBitB : ∀ {p : Prog k}, p.noBitB = true → Obl p
  | prim p, _ => .prim p
  | coin i, _ => .coin i
  | seq p q, h => by
    simp only [noBitB, Bool.and_eq_true] at h
    exact .seq (obl_of_noBitB h.1) (obl_of_noBitB h.2)
  | ifBlank i p q, h => by
    simp only [noBitB, Bool.and_eq_true] at h
    exact .ifBlank i (obl_of_noBitB h.1) (obl_of_noBitB h.2)
  | ifBit _ _ _, h => absurd h (by simp [noBitB])
  | loop i body, h => .loop i (obl_of_noBitB (p := body) h)

/-! ### The bit-serial transducers -/

theorem obl_sin (b : Bool) (i : Fin k) : Obl (sin b i) := .prim _

theorem obl_zipBody (g : SerOp) : Obl (zipBody g) := by
  unfold zipBody br
  refine .seq (.prim _) (.seq (.prim _) (.seq ?_ (.seq (.prim _) (.prim _))))
  refine .ifBit _ (.ifBit _ (.ifBit _ ?_ ?_ rfl) (.ifBit _ ?_ ?_ rfl) rfl)
    (.ifBit _ (.ifBit _ ?_ ?_ rfl) (.ifBit _ ?_ ?_ rfl) rfl) rfl
  all_goals exact .seq (.prim _) (.prim _)

theorem obl_zipP (g : SerOp) (c₀ : Bool) : Obl (zipP g c₀) := by
  unfold zipP zipInit zipFin takeHead
  refine .seq ?_ (.seq (.loop _ (obl_zipBody g)) ?_)
  · exact .seq (.prim _) (.seq (.prim _) (.seq (.prim _) (.seq (.prim _)
      (.seq (.seq (.prim _) (.prim _)) (.prim _)))))
  · exact .seq (.prim _) (.seq (.prim _) (.seq (.prim _) (.seq (.prim _)
      (.seq (.prim _) (.prim _)))))

theorem obl_zipW (g : SerOp) (c₀ : Bool) : Obl (zipW g c₀) :=
  .seq (obl_zipP g c₀) (.prim _)

end Prog

end SigabaNeo.Tape
