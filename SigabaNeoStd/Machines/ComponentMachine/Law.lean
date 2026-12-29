import SigabaNeoStd.Machines.Prog.ExactComponent
import SigabaNeo.Trusted.Circuit.Component
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Deterministic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Sequential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Simulation

/-!
# Exact probabilistic phases of fair-coin machines

The machines of Components (`SigabaNeo.Circuit.ComponentMachine`) are fair-coin multi-tape machines without oracle
channels, started on one word per tape. This file gives a compositional account of their exact
running times and output laws.

* `law M t c`: the law of the configuration of `M` after `t` steps from `c`, over fair coins.
* `Exact M ws T μ`: started on the words `ws`, on every coin sequence `M` is live before step `T`,
  and after `T` steps it has halted with its heads at the start, holding words drawn from `μ`.

## Main results

* `Exact.seq`: sequencing (`MultiTapeMachine.seq`) adds exact times and binds the laws, provided
  the second phase takes the same time on every store the first phase can produce.
* `Exact.ofDeterministic`: a deterministic machine with a known halting step.
* `Exact.relabel`: renaming the states (`relabel`) changes nothing.
* `Exact.implements`: an exact phase whose law is the law of a Component, for every admissible input,
  gives a machine implementing the Component (`implements_toComponent`).
-/

namespace SigabaNeo.ComponentMachines

open Cslib Turing MultiTapeMachine

variable {k : ℕ}

/-- A store: one word per work tape. -/
abbrev Store (k : ℕ) := Fin k → List Bool

/-- Fair-coin machines with `k` work tapes and no oracle channel. -/
abbrev PM (k : ℕ) (S : Type) := MultiTapePTM k Bool S (Fin 0)

/-- Configurations of those machines, on the empty input. -/
abbrev Conf (k : ℕ) (S : Type) := Config k Bool S (Fin 0) []

variable {S S' : Type}

/-- The configuration holding the words `ws` with all heads at the start, in state `q`. -/
def wcfg (q : Option S) (ws : Store k) : Conf k S := { tapes := wordsCfg [] q ws [] }

/-- The start configuration of `M` on the words `ws`. -/
abbrev startCfg (M : PM k S) (ws : Store k) : Conf k S := wcfg (some M.initial) ws

/-- A configuration without oracle channels is determined by its tapes. -/
theorem conf_ext {c c' : Conf k S} (h : c.tapes = c'.tapes) : c = c' :=
  Config.ext h (funext fun o => o.elim0)

/-- The law of the configuration after `t` steps from `c`, over fair coins. -/
noncomputable def law (M : PM k S) (t : ℕ) (c : Conf k S) : PMF (Conf k S) :=
  ProbComp.eval (M.runConfigFrom (ProbComp.uniform Bool) (fun o => o.elim0) t c)

@[simp] theorem law_zero (M : PM k S) (c : Conf k S) : law M 0 c = PMF.pure c := rfl

theorem law_add (M : PM k S) (a b : ℕ) (c : Conf k S) :
    law M (a + b) c = (law M a c).bind (law M b) := by
  unfold law MultiTapePTM.runConfigFrom
  rw [MultiTapeMachine.runConfigFrom_add, ProbComp.eval_bind]

theorem law_halted (M : PM k S) (t : ℕ) {c : Conf k S} (h : c.tapes.state = none) :
    law M t c = PMF.pure c := by
  unfold law MultiTapePTM.runConfigFrom
  rw [MultiTapeMachine.runConfigFrom_halted _ _ _ _ _ h, ProbComp.eval_pure]

/-- The configuration after one live step with the coin `bit`. -/
def exec (M : PM k S) (q : S) (c : Conf k S) (bit : Bool) : Conf k S :=
  match M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
  | .step a sym mv => c.step a sym mv
  | .query o _ => o.elim0

theorem law_one (M : PM k S) {c : Conf k S} {q : S} (h : c.tapes.state = some q) :
    law M 1 c = (Probability.PMF.uniformOfFintype Bool).map (exec M q c) := by
  unfold law MultiTapePTM.runConfigFrom
  simp only [MultiTapeMachine.runConfigFrom, h]
  rw [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_uniform, PMF.bind_map]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext bit
  simp only [Function.comp_apply, exec]
  cases M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
  | step a sym mv => rfl
  | query o _ => exact o.elim0

/-- A step that ignores the coin is deterministic. -/
theorem law_one_det (M : PM k S) {c c' : Conf k S} {q : S} (h : c.tapes.state = some q)
    (hc : ∀ bit, exec M q c bit = c') : law M 1 c = PMF.pure c' := by
  rw [law_one M h]
  have : exec M q c = fun _ => c' := funext hc
  rw [this]
  exact PMF.map_const _ _

/-! ### Exact phases -/

/-- Started on the words `ws`, `M` is live before step `T` on every coin sequence, and after `T`
steps it has halted with the words drawn from `μ` on its tapes, heads at the start. -/
structure Exact (M : PM k S) (ws : Store k) (T : ℕ) (μ : PMF (Store k)) : Prop where
  live : ∀ t < T, ∀ c ∈ (law M t (startCfg M ws)).support, c.tapes.state ≠ none
  final : law M T (startCfg M ws) = μ.map (wcfg none)

/-! ### Sequencing -/

section Seq

variable (A : PM k S) (B : PM k S')

/-- The coin program of a fair-coin machine commutes with maps. -/
theorem hchoose {α β : Type} (f : α → β) (choices : ReaderT Bool Id α) :
    (fun (ch : ReaderT Bool Id β) => ch <$> ProbComp.uniform Bool) (f <$> choices) =
      f <$> (fun (ch : ReaderT Bool Id α) => ch <$> ProbComp.uniform Bool) choices := by
  simp only [Functor.map_map]
  rfl

theorem law_seq_one {c : Conf k S} (h : c.tapes.state ≠ none) :
    law (A.seq B) 1 (Sequential.left B c) = (law A 1 c).map (Sequential.left B) := by
  unfold law MultiTapePTM.runConfigFrom
  rw [Sequential.runConfigFrom_one A B (fun ch => ch <$> ProbComp.uniform Bool)
    (fun f ch => hchoose f ch) _ c h, ProbComp.eval_map]

theorem law_seq_right (t : ℕ) (c : Conf k S') :
    law (A.seq B) t (Sequential.right c) = (law B t c).map Sequential.right := by
  unfold law MultiTapePTM.runConfigFrom
  rw [Sequential.runConfigFrom_right A B (fun ch => ch <$> ProbComp.uniform Bool)
    (fun f ch => hchoose f ch) _ t c, ProbComp.eval_map]

theorem law_seq_left {c : Conf k S} {T : ℕ}
    (hlive : ∀ t < T, ∀ c' ∈ (law A t c).support, c'.tapes.state ≠ none) :
    ∀ t ≤ T, law (A.seq B) t (Sequential.left B c) = (law A t c).map (Sequential.left B)
  | 0, _ => by simp
  | t + 1, ht => by
    rw [law_add, law_seq_left hlive t (by omega), PMF.bind_map, law_add, PMF.map_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
    exact law_seq_one A B (hlive t (by omega) c' hc')

theorem startCfg_seq (ws : Store k) :
    startCfg (A.seq B) ws = Sequential.left B (startCfg A ws) := rfl

theorem left_wcfg_none (s : Store k) :
    Sequential.left B (wcfg none s : Conf k S) = Sequential.right (startCfg B s) := rfl

theorem right_wcfg_none (s : Store k) :
    Sequential.right (wcfg none s : Conf k S') = (wcfg none s : Conf k (S ⊕ S')) := rfl

variable {A B}

/-- **Sequencing**: exact times add and laws bind, if the second phase takes the same time on
every store that the first phase can produce. -/
theorem Exact.seq {ws : Store k} {T₁ T₂ : ℕ} {μ : PMF (Store k)} {ν : Store k → PMF (Store k)}
    (hA : Exact A ws T₁ μ) (hB : ∀ s ∈ μ.support, Exact B s T₂ (ν s)) :
    Exact (A.seq B) ws (T₁ + T₂) (μ.bind ν) := by
  have hL := law_seq_left A B hA.live
  have hmid : ∀ u, law (A.seq B) (T₁ + u) (startCfg (A.seq B) ws) =
      μ.bind fun s => (law B u (startCfg B s)).map Sequential.right := by
    intro u
    rw [law_add, startCfg_seq, hL T₁ le_rfl, hA.final, PMF.map_comp, PMF.bind_map]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_
    simp only [Function.comp_apply, left_wcfg_none]
    exact law_seq_right A B u _
  refine ⟨fun t ht c hc => ?_, ?_⟩
  · by_cases ht₁ : t < T₁
    · rw [startCfg_seq, hL t ht₁.le] at hc
      obtain ⟨c', hc', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
      have := hA.live t ht₁ c' hc'
      revert this
      simp only [Sequential.left, Cfg.mapState]
      cases c'.tapes.state <;> simp
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp ht₁)
      rw [hmid u] at hc
      obtain ⟨s, hs, hc⟩ := (PMF.mem_support_bind_iff _ _ _).mp hc
      obtain ⟨c', hc', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
      have := (hB s hs).live u (by omega) c' hc'
      revert this
      simp only [Sequential.right, Cfg.mapState]
      cases c'.tapes.state <;> simp
  · rw [hmid T₂, PMF.map_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_
    rw [(hB s hs).final, PMF.map_comp]
    rfl

end Seq

/-! ### Deterministic machines -/

/-- The law of a deterministic embedding is the point mass at the deterministic run. -/
theorem law_ofDeterministic (tm : MultiTapeTM k Bool S) (t : ℕ) (c : Conf k S) :
    law (MultiTapePTM.ofDeterministic tm : PM k S) t c =
      PMF.pure { c with tapes := tm.runFrom c.tapes t } := by
  have h := MultiTapePTM.run_interpret_runConfigFrom_ofDeterministic tm (ProbComp.uniform Bool)
    (fun o => o.elim0) (fun q (s : Unit) => (fun a => (a, s)) <$> ProbComp.unifOracle q)
    (Probability.PMF.uniformOfFintype Bool)
    (fun s => by
      rw [OracleComp.run_interpret_stateless]
      exact congrArg (PMF.map (fun bit => (bit, s))) (ProbComp.eval_uniform Bool)) t c ()
  rw [OracleComp.run_interpret_stateless] at h
  have hout := congrArg (PMF.map Prod.fst) h
  rw [PMF.monad_map_eq_map, PMF.map_comp, PMF.pure_map] at hout
  change PMF.map id _ = _ at hout
  rw [PMF.map_id] at hout
  exact hout

/-- An exact deterministic run. -/
theorem Exact.ofDeterministic {tm : MultiTapeTM k Bool S} {s s' : Store k} {T : ℕ}
    (hh : tm.HaltsAt (wordsCfg [] (some tm.q₀) s []) T)
    (hr : tm.runFrom (wordsCfg [] (some tm.q₀) s []) T = wordsCfg [] none s' []) :
    Exact (MultiTapePTM.ofDeterministic tm : PM k S) s T (PMF.pure s') := by
  refine ⟨fun t ht c hc => ?_, ?_⟩
  · rw [law_ofDeterministic, PMF.support_pure, Set.mem_singleton_iff] at hc
    subst hc
    exact hh.2 t ht
  · rw [law_ofDeterministic, PMF.pure_map]
    congr 1
    exact conf_ext hr

/-! ### Renaming states -/

/-- `M` with its states renamed along `e`. -/
def relabel (M : PM k S) (e : S ≃ S') : PM k S' where
  initial := e M.initial
  tr q a w ans := Action.mapState e <$> M.tr (e.symm q) a w ans

theorem law_relabel (M : PM k S) (e : S ≃ S') (t : ℕ) (c : Conf k S) :
    law (relabel M e) t (c.mapState e) = (law M t c).map (Config.mapState e) := by
  unfold law MultiTapePTM.runConfigFrom
  rw [runConfigFrom_mapState M (relabel M e) (fun ch => ch <$> ProbComp.uniform Bool)
    (fun f ch => hchoose f ch) _ e (fun q a w ans => by simp [relabel]) t c, ProbComp.eval_map]

theorem Exact.relabel {M : PM k S} {ws : Store k} {T : ℕ} {μ : PMF (Store k)}
    (h : Exact M ws T μ) (e : S ≃ S') : Exact (relabel M e) ws T μ := by
  have hs : startCfg (ComponentMachines.relabel M e) ws = (startCfg M ws).mapState e := rfl
  refine ⟨fun t ht c hc => ?_, ?_⟩
  · rw [hs, law_relabel] at hc
    obtain ⟨c', hc', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
    have := h.live t ht c' hc'
    simpa using this
  · rw [hs, law_relabel, h.final, PMF.map_comp]
    rfl

/-! ### Machines of Components -/

/-- The machine of a Component given by a fair-coin machine on a finite state type. -/
noncomputable def toComponent (M : PM k S) [Fintype S] : Circuit.ComponentMachine where
  tapes := k
  states := Fintype.card S
  machine := relabel M (Fintype.equivFin S)

theorem configs_toComponent (M : PM k S) [Fintype S] (t : ℕ) (ws : Store k) :
    (toComponent M).configs t ws = (law (relabel M (Fintype.equivFin S)) t
      (startCfg (relabel M (Fintype.equivFin S)) ws)).map (·.tapes) := rfl

theorem descLen_toComponent (M : PM k S) [Fintype S] :
    (toComponent M).descLen = 6 * Fintype.card S * 3 ^ k * Circuit.ComponentMachine.entryBits k (Fintype.card S) :=
  rfl

/-- The words from the `p`-th tape on; the others blank. -/
def cut (p : ℕ) (ws : Store k) : Store k := fun i => if p ≤ i.val then ws i else []

theorem outView_cut (A : Circuit.ComponentMachine) (p : ℕ) (ws : Fin A.tapes → List Bool) :
    A.outView p (wordsCfg [] none (cut p ws) []) = A.outView p (wordsCfg [] none ws []) :=
  Circuit.ComponentMachine.outView_wordsCfg_congr A p fun i hi => by simp [cut, hi]

/-- **An exact phase with the law of a Component implements it**: the law of its final words, from the
first tape after the parameter tapes on, is the law of the output words. -/
theorem implements_toComponent (M : PM k S) [Fintype S] (component : Circuit.Component) (steps : List ℕ → ℕ)
    (h : ∀ ps xs, component.Admissible ps xs → ∃ μ : PMF (Store k),
      Exact M (component.inputStore k ps xs) (steps ps) μ ∧
      μ.map (cut ps.length) = (component.law ps xs).map (cut ps.length ∘ component.outputStore k ps)) :
    (toComponent M).Implements component steps where
  halts ps xs hx := by
    obtain ⟨μ, hf, -⟩ := h ps xs hx
    have h' := hf.relabel (Fintype.equivFin S)
    have e := configs_toComponent M (steps ps) (component.inputStore k ps xs)
    refine ⟨fun c hc => ?_, fun t ht c hc => ?_⟩
    · erw [e] at hc
      rw [h'.final, PMF.map_comp] at hc
      obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
      rfl
    · have e' := configs_toComponent M t (component.inputStore k ps xs)
      erw [e'] at hc
      obtain ⟨c', hc', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
      exact h'.live t ht c' hc'
  correct ps xs hx := by
    obtain ⟨μ, hf, hμ⟩ := h ps xs hx
    have h' := hf.relabel (Fintype.equivFin S)
    have e := configs_toComponent M (steps ps) (component.inputStore k ps xs)
    erw [e]
    rw [h'.final, PMF.map_comp]
    erw [PMF.map_comp]
    have e1 : ∀ ws : Store k, (toComponent M).outView ps.length (wordsCfg [] none ws []) =
        (toComponent M).outView ps.length (wordsCfg [] none (cut ps.length ws) []) :=
      fun ws => (outView_cut (toComponent M) _ ws).symm
    have e2 : ((toComponent M).outView ps.length ∘ ((fun x => x.tapes) ∘ wcfg none) : Store k → _) =
        (fun ws => (toComponent M).outView ps.length (wordsCfg [] none ws [])) ∘ cut ps.length := by
      funext ws; exact e1 ws
    erw [e2, ← PMF.map_comp, hμ, PMF.map_comp]
    congr 1
    funext ys
    exact outView_cut (toComponent M) _ _

end SigabaNeo.ComponentMachines
