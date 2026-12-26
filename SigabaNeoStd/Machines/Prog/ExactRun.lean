import SigabaNeoStd.Machines.Prog.Compile

/-!
# Exact running times of coin-free fair-coin machines

The time bounds of `SigabaNeoStd.Machines.Prog.Compile` are upper bounds. This file supplies the
generic machinery for **exact** running times: the step at which a machine first halts.

A fair-coin machine without oracle channels (`MultiTapePTM k Bool S Empty`) is *coin-free*
(`CoinFree`) when its transitions ignore the coin. Such a machine is exactly the embedding
`ofDeterministic (detOf M)` of a deterministic machine `detOf M` (`eq_ofDeterministic`), so its
fair-coin run is a point mass on the deterministic run. We analyse the run through `dstep M`, the
step taken with the coin `false`, and `drun M c n = (dstep M)^[n] c`; for a coin-free machine this
is the run of `detOf M` (`runFrom_detOf`). Working with `dstep` rather than with
`MultiTapeTM.step` lets the combinators of cslib-frontier (`seq`, `branch`, `repeatUntilBlank`,
which are defined on fair-coin machines) be unfolded definitionally.

`DHaltsAt M c t` says that the run from `c` is live before step `t` and halted at step `t`, and
`ExactWords M x s out t s'` says this for the run from the words `s` (all heads at the start) and
that the final configuration holds the words `s'`. Every combinator composes exact times:

* `ExactWords.seq`: the times add;
* `ExactWords.branch_nil`, `branch_ne_nil`, `branchBit_true`, `branchBit_false`: one test step;
* `ExactWords.repeatUntilBlank`: each round costs its body plus one test step;
* `ExactWords.ofDeterministic`: a deterministic run with a known halting step.

## Main results

* `eq_ofDeterministic`: a coin-free machine is the embedding of its deterministic machine.
* `haltsAt_detOf`, `runFrom_detOf`: `DHaltsAt` is `MultiTapeTM.HaltsAt` of `detOf M`.
-/

namespace SigabaNeo.Tape

open Cslib Turing MultiTapeMachine MultiTapePTM

variable {k : ℕ} {x : List Bool}

namespace Exact

/-! ### The coin-`false` step -/

/-- The empty answer vector of a machine without oracle channels. -/
def noAns : Empty → Option Bool := fun e => e.elim

/-- The action of a machine without oracle channels, as a tape action. -/
def toAct {S : Type} : MultiTapeMachine.Action k Bool S Empty → Turing.Action k Bool S
  | .step a _ _ => a
  | .query o _ => o.elim

/-- The tape action of `M` in state `q` reading `a`, `w`, with the coin `false`. -/
def act {S : Type} (M : MultiTapePTM k Bool S Empty) (q : S) (a : Option Bool)
    (w : Fin k → Option Bool) : Turing.Action k Bool S :=
  toAct (M.tr q a w noAns false)

/-- One step with the coin `false`. -/
def dstep {S : Type} (M : MultiTapePTM k Bool S Empty) (c : Cfg k Bool S x) : Cfg k Bool S x :=
  match c.state with
  | none => c
  | some q => (act M q c.inputSymbol c.workTapeSymbols).apply c

/-- `n` steps with the coin `false`. -/
def drun {S : Type} (M : MultiTapePTM k Bool S Empty) (c : Cfg k Bool S x) (n : ℕ) :
    Cfg k Bool S x :=
  (dstep M)^[n] c

variable {S S' : Type}

theorem dstep_of_halted (M : MultiTapePTM k Bool S Empty) {c : Cfg k Bool S x}
    (h : c.state = none) : dstep M c = c := by
  simp [dstep, h]

theorem dstep_of_state (M : MultiTapePTM k Bool S Empty) {c : Cfg k Bool S x} {q : S}
    (h : c.state = some q) : dstep M c = (act M q c.inputSymbol c.workTapeSymbols).apply c := by
  simp [dstep, h]

@[simp] theorem drun_zero (M : MultiTapePTM k Bool S Empty) (c : Cfg k Bool S x) :
    drun M c 0 = c := rfl

theorem drun_add (M : MultiTapePTM k Bool S Empty) (c : Cfg k Bool S x) (m n : ℕ) :
    drun M c (m + n) = drun M (drun M c m) n := by
  show (dstep M)^[m + n] c = (dstep M)^[n] ((dstep M)^[m] c)
  rw [Nat.add_comm, Function.iterate_add_apply]

theorem drun_succ' (M : MultiTapePTM k Bool S Empty) (c : Cfg k Bool S x) (n : ℕ) :
    drun M c (n + 1) = dstep M (drun M c n) := Function.iterate_succ_apply' _ _ _

theorem drun_one_add (M : MultiTapePTM k Bool S Empty) (c : Cfg k Bool S x) (n : ℕ) :
    drun M c (1 + n) = drun M (dstep M c) n := by
  rw [drun_add]; rfl

theorem drun_of_halted (M : MultiTapePTM k Bool S Empty) {c : Cfg k Bool S x}
    (h : c.state = none) (n : ℕ) : drun M c n = c :=
  Function.iterate_fixed (dstep_of_halted M h) n

/-! ### Exact halting -/

/-- The run from `c` is live before step `t` and halted at step `t`. -/
def DHaltsAt (M : MultiTapePTM k Bool S Empty) (c : Cfg k Bool S x) (t : ℕ) : Prop :=
  (drun M c t).state = none ∧ ∀ m < t, (drun M c m).state ≠ none

theorem DHaltsAt.le_of_halted {M : MultiTapePTM k Bool S Empty} {c : Cfg k Bool S x} {t m : ℕ}
    (h : DHaltsAt M c t) (hm : (drun M c m).state = none) : t ≤ m :=
  Nat.le_of_not_lt fun hlt => h.2 m hlt hm

theorem DHaltsAt.unique {M : MultiTapePTM k Bool S Empty} {c : Cfg k Bool S x} {t t' : ℕ}
    (h : DHaltsAt M c t) (h' : DHaltsAt M c t') : t = t' :=
  Nat.le_antisymm (h.le_of_halted h'.1) (h'.le_of_halted h.1)

theorem DHaltsAt.drun_eq {M : MultiTapePTM k Bool S Empty} {c : Cfg k Bool S x} {t m : ℕ}
    (h : DHaltsAt M c t) (hm : t ≤ m) : drun M c m = drun M c t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [drun_add, drun_of_halted M h.1]

/-- A live prefix followed by an exact run. -/
theorem DHaltsAt.add {M : MultiTapePTM k Bool S Empty} {c c₁ : Cfg k Bool S x} {t₁ t₂ : ℕ}
    (hlive : ∀ m < t₁, (drun M c m).state ≠ none) (hc₁ : drun M c t₁ = c₁)
    (h₂ : DHaltsAt M c₁ t₂) : DHaltsAt M c (t₁ + t₂) := by
  refine ⟨by rw [drun_add, hc₁]; exact h₂.1, fun m hm => ?_⟩
  by_cases hm₁ : m < t₁
  · exact hlive m hm₁
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hm₁)
    rw [drun_add, hc₁]
    exact h₂.2 d (by omega)

/-- One live step followed by an exact run. -/
theorem DHaltsAt.one_add {M : MultiTapePTM k Bool S Empty} {c : Cfg k Bool S x} {t : ℕ}
    (hlive : c.state ≠ none) (h : DHaltsAt M (dstep M c) t) : DHaltsAt M c (1 + t) :=
  DHaltsAt.add (fun m hm => by obtain rfl : m = 0 := by omega
                               exact hlive) rfl h

/-! ### Simulation through a state map -/

/-- Relabel the successor state of an action through `φ`. -/
def mapAct (φ : Option S → Option S') : MultiTapeMachine.Action k Bool S Empty →
    MultiTapeMachine.Action k Bool S' Empty
  | .step a sym mv => .step { a with state := φ a.state } sym mv
  | .query o _ => o.elim

theorem apply_mapState (φ : Option S → Option S') (a : Turing.Action k Bool S) (c : Cfg k Bool S x) :
    ({ a with state := φ a.state } : Turing.Action k Bool S').apply (c.mapState φ) =
      (a.apply c).mapState φ := by
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_ <;> rfl

/-- `N` simulates `M` through `φ` when every state `q` of `M` is sent to a live state of `N`
whose transitions are those of `q`, relabelled by `φ`. -/
def Simulates (N : MultiTapePTM k Bool S' Empty) (M : MultiTapePTM k Bool S Empty)
    (φ : Option S → Option S') : Prop :=
  ∀ q, ∃ q', φ (some q) = some q' ∧
    ∀ a w, N.tr q' a w noAns false = mapAct φ (M.tr q a w noAns false)

theorem Simulates.dstep {N : MultiTapePTM k Bool S' Empty} {M : MultiTapePTM k Bool S Empty}
    {φ : Option S → Option S'} (h : Simulates N M φ) {c : Cfg k Bool S x}
    (hc : c.state ≠ none) : Exact.dstep N (c.mapState φ) = (Exact.dstep M c).mapState φ := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hc
  obtain ⟨q', hq', htr⟩ := h q
  rw [dstep_of_state M hq, dstep_of_state N (q := q') (by simp [hq, hq'])]
  simp only [act]
  rw [show (c.mapState φ).inputSymbol = c.inputSymbol from rfl,
    show (c.mapState φ).workTapeSymbols = c.workTapeSymbols from rfl, htr]
  cases hM : M.tr q c.inputSymbol c.workTapeSymbols noAns false with
  | step a sym mv => exact apply_mapState φ a c
  | query o _ => exact o.elim

theorem Simulates.drun {N : MultiTapePTM k Bool S' Empty} {M : MultiTapePTM k Bool S Empty}
    {φ : Option S → Option S'} (h : Simulates N M φ) (c : Cfg k Bool S x) :
    ∀ n, (∀ m < n, (Exact.drun M c m).state ≠ none) →
      Exact.drun N (c.mapState φ) n = (Exact.drun M c n).mapState φ
  | 0, _ => rfl
  | n + 1, hlive => by
    rw [drun_succ', h.drun c n (fun m hm => hlive m (by omega)), drun_succ',
      h.dstep (hlive n (by omega))]

theorem Simulates.live {N : MultiTapePTM k Bool S' Empty} {M : MultiTapePTM k Bool S Empty}
    {φ : Option S → Option S'} (h : Simulates N M φ) {c : Cfg k Bool S x}
    (hc : c.state ≠ none) : (c.mapState φ).state ≠ none := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hc
  obtain ⟨q', hq', -⟩ := h q
  simp [hq, hq']

/-- A simulated exact run. -/
theorem Simulates.dhaltsAt_add {N : MultiTapePTM k Bool S' Empty} {M : MultiTapePTM k Bool S Empty}
    {φ : Option S → Option S'} (h : Simulates N M φ) {c : Cfg k Bool S x} {t t' : ℕ}
    (hM : DHaltsAt M c t) (hN : DHaltsAt N ((Exact.drun M c t).mapState φ) t') :
    DHaltsAt N (c.mapState φ) (t + t') :=
  DHaltsAt.add (fun m hm => by
      rw [h.drun c m (fun m' hm' => hM.2 m' (by omega))]
      exact h.live (hM.2 m hm))
    (h.drun c t hM.2) hN

/-- A simulated exact run that halts with the simulated machine. -/
theorem Simulates.dhaltsAt {N : MultiTapePTM k Bool S' Empty} {M : MultiTapePTM k Bool S Empty}
    {φ : Option S → Option S'} (h : Simulates N M φ) (hφ : φ none = none) {c : Cfg k Bool S x}
    {t : ℕ} (hM : DHaltsAt M c t) : DHaltsAt N (c.mapState φ) t := by
  have := h.dhaltsAt_add (t' := 0) hM ⟨by simp [hM.1, hφ], fun m hm => absurd hm (by omega)⟩
  simpa using this

/-! ### Exact runs on words -/

/-- From the words `s` (heads at the start, output `out`), `M` first halts at step `t`, holding
the words `s'` with the output unchanged. -/
def ExactWords (M : MultiTapePTM k Bool S Empty) (x : List Bool) (s : Store k) (out : List Bool)
    (t : ℕ) (s' : Store k) : Prop :=
  DHaltsAt M (wordsCfg x (some M.initial) s out) t ∧
    drun M (wordsCfg x (some M.initial) s out) t = wordsCfg x none s' out

theorem ExactWords.unique_time {M : MultiTapePTM k Bool S Empty} {s : Store k} {out : List Bool}
    {t t' : ℕ} {s₁ s₂ : Store k} (h : ExactWords M x s out t s₁) (h' : ExactWords M x s out t' s₂) :
    t = t' := h.1.unique h'.1

/-! ### Deterministic machines -/

theorem dstep_ofDeterministic (tm : MultiTapeTM k Bool S) (c : Cfg k Bool S x) :
    dstep (ofDeterministic tm : MultiTapePTM k Bool S Empty) c = tm.step c := by
  cases hc : c.state with
  | none => rw [dstep_of_halted _ hc, MultiTapeTM.step_of_halt hc]
  | some q => rw [dstep_of_state _ hc, MultiTapeTM.step_of_state hc]; rfl

theorem drun_ofDeterministic (tm : MultiTapeTM k Bool S) (c : Cfg k Bool S x) (n : ℕ) :
    drun (ofDeterministic tm : MultiTapePTM k Bool S Empty) c n = tm.runFrom c n := by
  show (dstep _)^[n] c = tm.step^[n] c
  rw [show dstep (ofDeterministic tm : MultiTapePTM k Bool S Empty) = tm.step from
    funext (dstep_ofDeterministic tm)]

/-- An exact deterministic run on words. -/
theorem ExactWords.ofDeterministic {tm : MultiTapeTM k Bool S} {s s' : Store k} {out : List Bool}
    {t : ℕ} (hh : tm.HaltsAt (wordsCfg x (some tm.q₀) s out) t)
    (hr : tm.runFrom (wordsCfg x (some tm.q₀) s out) t = wordsCfg x none s' out) :
    ExactWords (ofDeterministic tm : MultiTapePTM k Bool S Empty) x s out t s' := by
  refine ⟨⟨?_, fun m hm => ?_⟩, ?_⟩
  · rw [drun_ofDeterministic]; exact hh.1
  · rw [drun_ofDeterministic]; exact hh.2 m hm
  · rw [drun_ofDeterministic]; exact hr

/-- `HaltsAt` from the configuration one step before halting. -/
theorem haltsAt_of_pred {tm : MultiTapeTM k Bool S} {c : Cfg k Bool S x} {t : ℕ}
    (hlive : (tm.runFrom c t).state ≠ none) (hh : (tm.runFrom c (t + 1)).state = none) :
    tm.HaltsAt c (t + 1) := by
  refine ⟨hh, fun m hm hm' => hlive ?_⟩
  rw [MultiTapeTM.runFrom_eq_of_halt tm c (show m ≤ t by omega) hm']
  exact hm'

/-! ### Sequencing -/

theorem simulates_seq_left (A : MultiTapePTM k Bool S Empty) (B : MultiTapePTM k Bool S' Empty) :
    Simulates (A.seq B) A (MultiTapeTM.handOver B.initial) := by
  intro q
  refine ⟨.inl q, rfl, fun a w => ?_⟩
  show Sequential.leftAction B.initial (A.tr q a w noAns false) = _
  cases A.tr q a w noAns false with
  | step act sym mv => rfl
  | query o _ => exact o.elim

theorem simulates_seq_right (A : MultiTapePTM k Bool S Empty) (B : MultiTapePTM k Bool S' Empty) :
    Simulates (A.seq B) B (Option.map Sum.inr) := by
  intro q
  refine ⟨.inr q, rfl, fun a w => ?_⟩
  show Sequential.rightAction (B.tr q a w noAns false) = _
  cases B.tr q a w noAns false with
  | step act sym mv => rfl
  | query o _ => exact o.elim

/-- **Sequencing**: exact times add. -/
theorem ExactWords.seq {A : MultiTapePTM k Bool S Empty} {B : MultiTapePTM k Bool S' Empty}
    {s s₁ s₂ : Store k} {out : List Bool} {t₁ t₂ : ℕ}
    (h₁ : ExactWords A x s out t₁ s₁) (h₂ : ExactWords B x s₁ out t₂ s₂) :
    ExactWords (A.seq B) x s out (t₁ + t₂) s₂ := by
  have hstart : (wordsCfg x (some (A.seq B).initial) s out : Cfg k Bool (S ⊕ S') x) =
      (wordsCfg x (some A.initial) s out).mapState (MultiTapeTM.handOver B.initial) := rfl
  have hmid : (drun A (wordsCfg x (some A.initial) s out) t₁).mapState
      (MultiTapeTM.handOver B.initial) =
      (wordsCfg x (some B.initial) s₁ out).mapState (Option.map Sum.inr) := by
    rw [h₁.2]; rfl
  have hR := (simulates_seq_right A B).dhaltsAt rfl h₂.1
  rw [← hmid] at hR
  refine ⟨?_, ?_⟩
  · rw [hstart]
    exact (simulates_seq_left A B).dhaltsAt_add h₁.1 hR
  · rw [hstart, drun_add, (simulates_seq_left A B).drun _ t₁ h₁.1.2, hmid,
      (simulates_seq_right A B).drun _ t₂ h₂.1.2, h₂.2]
    rfl

/-! ### Branching -/

theorem simulates_branch_left (i : Fin k) (A : MultiTapePTM k Bool S Empty)
    {S₂ : Type} (B : MultiTapePTM k Bool S₂ Empty) :
    Simulates (branch i A B) A (Option.map fun q => some (Sum.inl q)) := by
  intro q
  refine ⟨some (.inl q), rfl, fun a w => ?_⟩
  show MultiTapeMachine.Action.mapState _ (A.tr q a w noAns false) = _
  cases A.tr q a w noAns false with
  | step act sym mv => rfl
  | query o _ => exact o.elim

theorem simulates_branch_right (i : Fin k) {S₁ : Type} (A : MultiTapePTM k Bool S₁ Empty)
    (B : MultiTapePTM k Bool S Empty) :
    Simulates (branch i A B) B (Option.map fun q => some (Sum.inr q)) := by
  intro q
  refine ⟨some (.inr q), rfl, fun a w => ?_⟩
  show MultiTapeMachine.Action.mapState _ (B.tr q a w noAns false) = _
  cases B.tr q a w noAns false with
  | step act sym mv => rfl
  | query o _ => exact o.elim

theorem simulates_branchBit_left (i : Fin k) (A : MultiTapePTM k Bool S Empty)
    {S₂ : Type} (B : MultiTapePTM k Bool S₂ Empty) :
    Simulates (branchBit i A B) A (Option.map fun q => some (Sum.inl q)) := by
  intro q
  refine ⟨some (.inl q), rfl, fun a w => ?_⟩
  show MultiTapeMachine.Action.mapState _ (A.tr q a w noAns false) = _
  cases A.tr q a w noAns false with
  | step act sym mv => rfl
  | query o _ => exact o.elim

theorem simulates_branchBit_right (i : Fin k) {S₁ : Type} (A : MultiTapePTM k Bool S₁ Empty)
    (B : MultiTapePTM k Bool S Empty) :
    Simulates (branchBit i A B) B (Option.map fun q => some (Sum.inr q)) := by
  intro q
  refine ⟨some (.inr q), rfl, fun a w => ?_⟩
  show MultiTapeMachine.Action.mapState _ (B.tr q a w noAns false) = _
  cases B.tr q a w noAns false with
  | step act sym mv => rfl
  | query o _ => exact o.elim

theorem workTapeSymbols_wordsCfg {S : Type} (q : Option S) (s : Store k) (out : List Bool)
    (i : Fin k) : (wordsCfg x q s out : Cfg k Bool S x).workTapeSymbols i = (s i).head? := by
  show tapeOfList (s i) 0 = _
  cases h : s i <;> simp [tapeOfList_zero]

/-- The first step of a branch on a word configuration. -/
theorem dstep_branch {S₁ S₂ : Type} (i : Fin k) (A : MultiTapePTM k Bool S₁ Empty)
    (B : MultiTapePTM k Bool S₂ Empty) (s : Store k) (out : List Bool) :
    dstep (branch i A B) (wordsCfg x (some (branch i A B).initial) s out) =
      wordsCfg x (some (some (if s i = [] then .inr B.initial else .inl A.initial))) s out := by
  rw [dstep_of_state _ rfl]
  simp only [act, toAct]
  show (RepeatUntilBlank.idle (some (some ((_ : Option Bool).elim (Sum.inr B.initial)
    fun _ => Sum.inl A.initial)))).apply _ = _
  rw [RepeatUntilBlank.apply_idle_wordsCfg, workTapeSymbols_wordsCfg]
  cases h : s i <;> simp

/-- The first step of a bit branch on a word configuration. -/
theorem dstep_branchBit {S₁ S₂ : Type} (i : Fin k) (A : MultiTapePTM k Bool S₁ Empty)
    (B : MultiTapePTM k Bool S₂ Empty) (s : Store k) (out : List Bool) :
    dstep (branchBit i A B) (wordsCfg x (some (branchBit i A B).initial) s out) =
      wordsCfg x (some (some (if (s i).head? = some true then .inl A.initial else .inr B.initial)))
        s out := by
  rw [dstep_of_state _ rfl]
  simp only [act, toAct]
  show (RepeatUntilBlank.idle (some (some (if _ = some true then Sum.inl A.initial
    else Sum.inr B.initial)))).apply _ = _
  rw [RepeatUntilBlank.apply_idle_wordsCfg, workTapeSymbols_wordsCfg]

theorem ExactWords.branch_nil {S₁ S₂ : Type} (i : Fin k) (A : MultiTapePTM k Bool S₁ Empty)
    {B : MultiTapePTM k Bool S₂ Empty} {s s' : Store k} {out : List Bool} {t : ℕ}
    (hi : s i = []) (h : ExactWords B x s out t s') :
    ExactWords (branch i A B) x s out (1 + t) s' := by
  have hc : dstep (branch i A B) (wordsCfg x (some (branch i A B).initial) s out) =
      (wordsCfg x (some B.initial) s out).mapState (Option.map fun q => some (Sum.inr q)) := by
    rw [dstep_branch]; simp only [hi, ↓reduceIte]; rfl
  refine ⟨DHaltsAt.one_add (by simp [wordsCfg]) ?_, ?_⟩
  · rw [hc]; exact (simulates_branch_right i A B).dhaltsAt rfl h.1
  · rw [drun_one_add, hc, (simulates_branch_right i A B).drun _ t h.1.2, h.2]; rfl

theorem ExactWords.branch_ne_nil {S₁ S₂ : Type} (i : Fin k) {A : MultiTapePTM k Bool S₁ Empty}
    (B : MultiTapePTM k Bool S₂ Empty) {s s' : Store k} {out : List Bool} {t : ℕ}
    (hi : s i ≠ []) (h : ExactWords A x s out t s') :
    ExactWords (branch i A B) x s out (1 + t) s' := by
  have hc : dstep (branch i A B) (wordsCfg x (some (branch i A B).initial) s out) =
      (wordsCfg x (some A.initial) s out).mapState (Option.map fun q => some (Sum.inl q)) := by
    rw [dstep_branch]; simp only [hi, ↓reduceIte]; rfl
  refine ⟨DHaltsAt.one_add (by simp [wordsCfg]) ?_, ?_⟩
  · rw [hc]; exact (simulates_branch_left i A B).dhaltsAt rfl h.1
  · rw [drun_one_add, hc, (simulates_branch_left i A B).drun _ t h.1.2, h.2]; rfl

theorem ExactWords.branchBit_true {S₁ S₂ : Type} (i : Fin k) {A : MultiTapePTM k Bool S₁ Empty}
    (B : MultiTapePTM k Bool S₂ Empty) {s s' : Store k} {out : List Bool} {t : ℕ}
    (hi : (s i).head? = some true) (h : ExactWords A x s out t s') :
    ExactWords (branchBit i A B) x s out (1 + t) s' := by
  have hc : dstep (branchBit i A B) (wordsCfg x (some (branchBit i A B).initial) s out) =
      (wordsCfg x (some A.initial) s out).mapState (Option.map fun q => some (Sum.inl q)) := by
    rw [dstep_branchBit]; simp only [hi, ↓reduceIte]; rfl
  refine ⟨DHaltsAt.one_add (by simp [wordsCfg]) ?_, ?_⟩
  · rw [hc]; exact (simulates_branchBit_left i A B).dhaltsAt rfl h.1
  · rw [drun_one_add, hc, (simulates_branchBit_left i A B).drun _ t h.1.2, h.2]; rfl

theorem ExactWords.branchBit_false {S₁ S₂ : Type} (i : Fin k) (A : MultiTapePTM k Bool S₁ Empty)
    {B : MultiTapePTM k Bool S₂ Empty} {s s' : Store k} {out : List Bool} {t : ℕ}
    (hi : (s i).head? ≠ some true) (h : ExactWords B x s out t s') :
    ExactWords (branchBit i A B) x s out (1 + t) s' := by
  have hc : dstep (branchBit i A B) (wordsCfg x (some (branchBit i A B).initial) s out) =
      (wordsCfg x (some B.initial) s out).mapState (Option.map fun q => some (Sum.inr q)) := by
    rw [dstep_branchBit]; simp only [hi, ↓reduceIte]; rfl
  refine ⟨DHaltsAt.one_add (by simp [wordsCfg]) ?_, ?_⟩
  · rw [hc]; exact (simulates_branchBit_right i A B).dhaltsAt rfl h.1
  · rw [drun_one_add, hc, (simulates_branchBit_right i A B).drun _ t h.1.2, h.2]; rfl

/-! ### Loops -/

theorem simulates_repeat (i : Fin k) (body : MultiTapePTM k Bool S Empty) :
    Simulates (repeatUntilBlank i body) body (MultiTapeTM.handOver ()) := by
  intro q
  refine ⟨.inl q, rfl, fun a w => ?_⟩
  show RepeatUntilBlank.runAction (body.tr q a w noAns false) = _
  cases body.tr q a w noAns false with
  | step act sym mv => rfl
  | query o _ => exact o.elim

/-- The blank test of a loop on a word configuration. -/
theorem dstep_check (i : Fin k) (body : MultiTapePTM k Bool S Empty) (s : Store k)
    (out : List Bool) :
    dstep (repeatUntilBlank i body) (wordsCfg x (some (.inr ())) s out) =
      wordsCfg x (if s i = [] then none else some (.inl body.initial)) s out := by
  rw [dstep_of_state _ rfl]
  simp only [act, toAct]
  show (RepeatUntilBlank.idle ((_ : Option Bool).map fun _ => Sum.inl body.initial)).apply _ = _
  rw [RepeatUntilBlank.apply_idle_wordsCfg, workTapeSymbols_wordsCfg]
  cases h : s i <;> simp

/-- **Loops**: if every round of the body, from the store `f^[j] s` reached after `j` rounds, is
exact with time `T (f^[j] s)`, and the test tape is blank after round `n + 1` and only then, the
loop is exact with time `∑_{j ≤ n} (T (f^[j] s) + 1)`. -/
theorem ExactWords.repeatUntilBlank (i : Fin k) {body : MultiTapePTM k Bool S Empty}
    (out : List Bool) (f : Store k → Store k) (T : Store k → ℕ) :
    ∀ (n : ℕ) (s : Store k),
      (∀ j ≤ n, ExactWords body x (f^[j] s) out (T (f^[j] s)) (f^[j + 1] s)) →
      (∀ j < n, (f^[j + 1] s) i ≠ []) → (f^[n + 1] s) i = [] →
      ExactWords (MultiTapePTM.repeatUntilBlank i body) x s out
        (∑ j ∈ Finset.range (n + 1), (T (f^[j] s) + 1)) (f^[n + 1] s) := by
  -- one round, up to the test
  have hbody : ∀ (s : Store k), ExactWords body x s out (T s) (f s) →
      (∀ m < T s, (drun (MultiTapePTM.repeatUntilBlank i body)
        (wordsCfg x (some (MultiTapePTM.repeatUntilBlank i body).initial) s out) m).state ≠ none) ∧
      drun (MultiTapePTM.repeatUntilBlank i body) (wordsCfg x (some (MultiTapePTM.repeatUntilBlank i body).initial) s out)
        (T s) = wordsCfg x (some (.inr ())) (f s) out := by
    intro s h
    have hstart : (wordsCfg x (some (MultiTapePTM.repeatUntilBlank i body).initial) s out :
        Cfg k Bool (S ⊕ Unit) x) =
        (wordsCfg x (some body.initial) s out).mapState (MultiTapeTM.handOver ()) := rfl
    refine ⟨fun m hm => ?_, ?_⟩
    · rw [hstart, (simulates_repeat i body).drun _ m (fun m' hm' => h.1.2 m' (by omega))]
      exact (simulates_repeat i body).live (h.1.2 m hm)
    · rw [hstart, (simulates_repeat i body).drun _ _ h.1.2, h.2]; rfl
  intro n
  induction n with
  | zero =>
    intro s hb _ hlast
    have h0 := hb 0 le_rfl
    simp only [zero_add, Finset.sum_range_one, Function.iterate_zero, id_eq,
      Function.iterate_one] at h0 hlast ⊢
    obtain ⟨hlive, hrun⟩ := hbody s h0
    have hfin : drun (MultiTapePTM.repeatUntilBlank i body)
        (wordsCfg x (some (MultiTapePTM.repeatUntilBlank i body).initial) s out) (T s + 1) =
        wordsCfg x none (f s) out := by
      rw [drun_succ', hrun, dstep_check]; simp only [hlast, ↓reduceIte]
    refine ⟨⟨by rw [hfin]; rfl, fun m hm => ?_⟩, hfin⟩
    rcases Nat.lt_or_ge m (T s) with h | h
    · exact hlive m h
    · obtain rfl : m = T s := by omega
      rw [hrun]; simp [wordsCfg]
  | succ n ih =>
    intro s hb hmid hlast
    have h0 := hb 0 (by omega)
    simp only [Function.iterate_zero, id_eq, zero_add, Function.iterate_one] at h0
    obtain ⟨hlive, hrun⟩ := hbody s h0
    have hne : f s i ≠ [] := by simpa using hmid 0 (by omega)
    have hstep : drun (MultiTapePTM.repeatUntilBlank i body)
        (wordsCfg x (some (MultiTapePTM.repeatUntilBlank i body).initial) s out) (T s + 1) =
        wordsCfg x (some (MultiTapePTM.repeatUntilBlank i body).initial) (f s) out := by
      rw [drun_succ', hrun, dstep_check]; simp only [hne, ↓reduceIte]; rfl
    have hrest := ih (f s) (fun j hj => by
        have := hb (j + 1) (by omega)
        rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at this)
      (fun j hj => by
        have := hmid (j + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this)
      (by rwa [Function.iterate_succ_apply] at hlast)
    have hsum : ∑ j ∈ Finset.range (n + 1 + 1), (T (f^[j] s) + 1) =
        (T s + 1) + ∑ j ∈ Finset.range (n + 1), (T (f^[j] (f s)) + 1) := by
      rw [Finset.sum_range_succ', Nat.add_comm]
      simp [Function.iterate_succ_apply]
    rw [hsum, show f^[n + 1 + 1] s = f^[n + 1] (f s) from Function.iterate_succ_apply _ _ _]
    refine ⟨DHaltsAt.add (fun m hm => ?_) hstep hrest.1, ?_⟩
    · rcases Nat.lt_or_ge m (T s) with h | h
      · exact hlive m h
      · obtain rfl : m = T s := by omega
        rw [hrun]; simp [wordsCfg]
    · rw [drun_add, hstep, hrest.2]

/-! ### Coin-free machines -/

/-- The transitions ignore the coin. -/
def CoinFree (M : MultiTapePTM k Bool S Empty) : Prop :=
  ∀ q a w ans, M.tr q a w ans true = M.tr q a w ans false

/-- The deterministic machine of a fair-coin machine, taking the coin `false`. -/
noncomputable def detOf (M : MultiTapePTM k Bool S Empty) : MultiTapeTM k Bool S :=
  MultiTapeTM.ofTr M.initial (act M)

theorem eq_noAns (ans : Empty → Option Bool) : ans = noAns := funext fun e => e.elim

/-- **A coin-free machine is the embedding of its deterministic machine.** -/
theorem eq_ofDeterministic {M : MultiTapePTM k Bool S Empty} (h : CoinFree M) :
    M = ofDeterministic (detOf M) := by
  refine MultiTapeMachine.ext rfl ?_
  funext q a w ans b
  show M.tr q a w ans b = .step ((detOf M).tr q a w) (fun _ => none) (fun _ => 0)
  rw [detOf, MultiTapeTM.tr_ofTr, eq_noAns ans]
  have hb : M.tr q a w noAns b = M.tr q a w noAns false := by
    cases b
    · rfl
    · exact h q a w noAns
  rw [hb, act]
  cases hM : M.tr q a w noAns false with
  | step act sym mv =>
    simp only [toAct]
    congr 1 <;> funext e <;> exact e.elim
  | query o _ => exact o.elim

theorem dstep_eq_step_detOf (M : MultiTapePTM k Bool S Empty) (c : Cfg k Bool S x) :
    dstep M c = (detOf M).step c := by
  cases hc : c.state with
  | none => rw [dstep_of_halted _ hc, MultiTapeTM.step_of_halt hc]
  | some q => rw [dstep_of_state _ hc, MultiTapeTM.step_of_state hc, detOf, MultiTapeTM.tr_ofTr]

/-- The run with the coin `false` is the run of the deterministic machine. -/
theorem runFrom_detOf (M : MultiTapePTM k Bool S Empty) (c : Cfg k Bool S x) (n : ℕ) :
    (detOf M).runFrom c n = drun M c n := by
  show (detOf M).step^[n] c = (dstep M)^[n] c
  rw [show dstep M = (detOf M).step from funext (dstep_eq_step_detOf M)]

theorem haltsAt_detOf {M : MultiTapePTM k Bool S Empty} {c : Cfg k Bool S x} {t : ℕ}
    (h : DHaltsAt M c t) : (detOf M).HaltsAt c t :=
  ⟨by rw [runFrom_detOf]; exact h.1, fun m hm => by rw [runFrom_detOf]; exact h.2 m hm⟩

theorem coinFree_ofDeterministic (tm : MultiTapeTM k Bool S) :
    CoinFree (ofDeterministic tm : MultiTapePTM k Bool S Empty) := fun _ _ _ _ => rfl

theorem coinFree_seq {A : MultiTapePTM k Bool S Empty} {B : MultiTapePTM k Bool S' Empty}
    (hA : CoinFree A) (hB : CoinFree B) : CoinFree (A.seq B) := by
  rintro (q | q) a w ans
  · show Sequential.leftAction B.initial (A.tr q a w ans true) =
      Sequential.leftAction B.initial (A.tr q a w ans false)
    rw [hA]
  · show Sequential.rightAction (B.tr q a w ans true) = Sequential.rightAction (B.tr q a w ans false)
    rw [hB]

theorem coinFree_branch {S₁ S₂ : Type} (i : Fin k) {A : MultiTapePTM k Bool S₁ Empty}
    {B : MultiTapePTM k Bool S₂ Empty} (hA : CoinFree A) (hB : CoinFree B) :
    CoinFree (branch i A B) := by
  rintro (_ | q | q) a w ans
  · rfl
  · show MultiTapeMachine.Action.mapState _ (A.tr q a w ans true) =
      MultiTapeMachine.Action.mapState _ (A.tr q a w ans false)
    rw [hA]
  · show MultiTapeMachine.Action.mapState _ (B.tr q a w ans true) =
      MultiTapeMachine.Action.mapState _ (B.tr q a w ans false)
    rw [hB]

theorem coinFree_branchBit {S₁ S₂ : Type} (i : Fin k) {A : MultiTapePTM k Bool S₁ Empty}
    {B : MultiTapePTM k Bool S₂ Empty} (hA : CoinFree A) (hB : CoinFree B) :
    CoinFree (branchBit i A B) := by
  rintro (_ | q | q) a w ans
  · rfl
  · show MultiTapeMachine.Action.mapState _ (A.tr q a w ans true) =
      MultiTapeMachine.Action.mapState _ (A.tr q a w ans false)
    rw [hA]
  · show MultiTapeMachine.Action.mapState _ (B.tr q a w ans true) =
      MultiTapeMachine.Action.mapState _ (B.tr q a w ans false)
    rw [hB]

theorem coinFree_repeatUntilBlank (i : Fin k) {body : MultiTapePTM k Bool S Empty}
    (h : CoinFree body) : CoinFree (repeatUntilBlank i body) := by
  rintro (q | _) a w ans
  · show RepeatUntilBlank.runAction (body.tr q a w ans true) =
      RepeatUntilBlank.runAction (body.tr q a w ans false)
    rw [h]
  · rfl

end Exact

end SigabaNeo.Tape
