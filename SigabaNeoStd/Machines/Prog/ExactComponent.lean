import SigabaNeoStd.Machines.Prog.ExactBounds
import SigabaNeoStd.Machines.Prog.ExactFast
import SigabaNeo.Trusted.Circuit.Component

/-!
# Tape programs as machines of Components

An implementation of a Component (`SigabaNeo.Circuit.Impl`) is a machine of type
`MultiTapePTM k Bool (Fin n) (Fin 0)` (`SigabaNeo.Circuit.ComponentMachine`), started on the words of its
tapes with an empty input tape. The compiled machine `compile p` of a tape program has the state
type `p.State` and no oracle channel (`Empty`). This file supplies the adapter.

* `Exact.relabel tm e`: the deterministic machine `tm` with its states renamed along `e`; its run
  is the run of `tm`, renamed (`runFrom_relabel`).
* `Prog.componentMachine p`: the deterministic machine of `compile p`, its states renamed to
  `Fin (Fintype.card p.State)`, embedded as a fair-coin machine without oracle channels.

## Main results

* `Prog.configs_componentMachine`: the law of the configuration after `t` steps
  is the point mass at the renamed coin-`false` run of `compile p`.
* `Prog.haltsExactly_componentMachine`: for a coin-free, well-formed program, the machine started on the
  words `s` halts after exactly `exactTime p s` steps on every coin sequence.
* `Prog.configs_componentMachine_exactTime`: at that step the machine holds the words `run p s`, halted.
-/

namespace SigabaNeo.Circuit

/-- The words of the outputs on the first tapes, parameter tapes included: the layout programs are
written for, before `Prog.relay` moves the outputs past the parameter tapes. -/
def Component.outputStore0 (component : Component) (k : ℕ) (ps : List ℕ) (ys : List (List ℕ)) : Fin k → List Bool :=
  fun i => (component.words ps component.outputs ys).getD i.val []

/-- Words that agree from the `p`-th tape on give the same end view. -/
theorem ComponentMachine.outView_wordsCfg_congr (A : ComponentMachine) (p : ℕ) {ws ws' : Fin A.tapes → List Bool}
    (h : ∀ i : Fin A.tapes, p ≤ i.val → ws i = ws' i) :
    A.outView p (Turing.wordsCfg [] none ws []) = A.outView p (Turing.wordsCfg [] none ws' []) := by
  unfold ComponentMachine.outView
  congr 1; congr 1; congr 1
  funext i
  split_ifs with hi
  · simp [Turing.wordsCfg, h i hi]
  · rfl

end SigabaNeo.Circuit

namespace SigabaNeo.Tape

open Cslib Turing MultiTapeMachine MultiTapePTM Exact

variable {k : ℕ} {x : List Bool}

namespace Exact

variable {S S' : Type}

/-- The deterministic machine `tm` with its states renamed along `e`. -/
noncomputable def relabel (tm : MultiTapeTM k Bool S) (e : S ≃ S') : MultiTapeTM k Bool S' :=
  MultiTapeTM.ofTr (e tm.q₀) fun q a w =>
    { tm.tr (e.symm q) a w with state := (tm.tr (e.symm q) a w).state.map e }

theorem step_relabel (tm : MultiTapeTM k Bool S) (e : S ≃ S') (c : Cfg k Bool S x) :
    (relabel tm e).step (c.mapState (Option.map e)) = (tm.step c).mapState (Option.map e) := by
  cases hc : c.state with
  | none =>
    rw [MultiTapeTM.step_of_halt (by simp [hc]), MultiTapeTM.step_of_halt hc]
  | some q =>
    rw [MultiTapeTM.step_of_state (q := e q) (by simp [hc]), MultiTapeTM.step_of_state hc]
    simp only [relabel, MultiTapeTM.tr_ofTr, Equiv.symm_apply_apply]
    exact apply_mapState (Option.map e) _ c

theorem runFrom_relabel (tm : MultiTapeTM k Bool S) (e : S ≃ S') (c : Cfg k Bool S x) :
    ∀ n, (relabel tm e).runFrom (c.mapState (Option.map e)) n =
      (tm.runFrom c n).mapState (Option.map e)
  | 0 => rfl
  | n + 1 => by
    rw [MultiTapeTM.runFrom_succ, runFrom_relabel tm e c n, step_relabel,
      MultiTapeTM.runFrom_succ]

theorem q₀_relabel (tm : MultiTapeTM k Bool S) (e : S ≃ S') : (relabel tm e).q₀ = e tm.q₀ := rfl

end Exact

end SigabaNeo.Tape

/-! ### Input lengths of a Component -/

namespace SigabaNeo.Circuit.Component

variable (component : Component)

@[simp] theorem length_bitsBE (w x : ℕ) : (bitsBE w x).length = w := by simp [bitsBE]

theorem length_getD_eq (l : List (List Bool)) (i : ℕ) :
    (l.getD i []).length = (l.map List.length).getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

/-- The lengths of the words of a list of ports depend only on the parameters. -/
theorem map_length_words {ps : List ℕ} :
    ∀ {ports : List Port} {xs : List (List ℕ)}, component.Shaped ps ports xs →
      (component.words ps ports xs).map List.length =
        ports.map fun p => p.count.eval 0 (component.env ps) * p.width.eval 0 (component.env ps)
  | [], xs, _ => by simp [words]
  | p :: ports, [], h => by simp [Shaped] at h
  | p :: ports, x :: xs, h => by
    obtain ⟨hl, hx⟩ := h
    have hp := hx (p, x) (by simp)
    have ht : component.Shaped ps ports xs :=
      ⟨by simpa using hl, fun q hq => hx q (List.mem_cons_of_mem _ hq)⟩
    have ih := map_length_words ht
    simp only [words, List.zip_cons_cons, List.map_cons] at ih ⊢
    refine congrArg₂ _ ?_ ih
    rw [List.length_flatMap]
    simp only [length_bitsBE, List.map_const', List.sum_replicate, smul_eq_mul, hp.1]

/-- Zero inputs of the right shape. -/
def zeroInputs (ps : List ℕ) : List (List ℕ) :=
  component.inputs.map fun p => List.replicate (p.count.eval 0 (component.env ps)) 0

theorem shaped_zeros (ps : List ℕ) : ∀ ports : List Port,
    component.Shaped ps ports (ports.map fun p => List.replicate (p.count.eval 0 (component.env ps)) 0)
  | [] => ⟨rfl, by simp⟩
  | p :: ports => by
    obtain ⟨hl, hx⟩ := shaped_zeros ps ports
    refine ⟨by simp, fun q hq => ?_⟩
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨by simp, fun x hx => by
        rw [(List.mem_replicate.mp hx).2]; exact Nat.two_pow_pos _⟩
    · exact hx q hq

theorem shaped_zeroInputs (ps : List ℕ) : component.Shaped ps component.inputs (component.zeroInputs ps) :=
  component.shaped_zeros ps component.inputs

/-- The words on the tapes at the start have lengths that depend only on the parameters. -/
theorem length_inputStore {k : ℕ} {ps : List ℕ} {xs xs' : List (List ℕ)}
    (h : component.Shaped ps component.inputs xs) (h' : component.Shaped ps component.inputs xs') (i : Fin k) :
    (component.inputStore k ps xs i).length = (component.inputStore k ps xs' i).length := by
  simp only [inputStore, length_getD_eq, List.map_append, component.map_length_words h,
    component.map_length_words h']

end SigabaNeo.Circuit.Component

namespace SigabaNeo.Tape

open Cslib Turing MultiTapeMachine MultiTapePTM Exact

variable {k : ℕ} {x : List Bool}

namespace Prog

/-- The renaming of the states of `compile p` to `Fin (Fintype.card p.State)`. -/
noncomputable def stateEquiv (p : Prog k) : p.State ≃ Fin (Fintype.card p.State) :=
  Fintype.equivFin p.State

/-- **The machine of a program, as a machine of a Component**: the deterministic machine of `compile p`
with its states numbered, embedded as a fair-coin machine without oracle channels. -/
noncomputable abbrev componentMachine (p : Prog k) : Circuit.ComponentMachine where
  tapes := k
  states := Fintype.card p.State
  machine := ofDeterministic (relabel (detOf (compile p)) p.stateEquiv)

/-- The law of the configuration after `t` steps of a deterministic embedding without oracle
channels, run with fair coins: the point mass at the deterministic run. -/
theorem eval_runConfigFrom_ofDeterministic {S : Type} (tm : MultiTapeTM k Bool S) (t : ℕ)
    (cfg : MultiTapeMachine.Config k Bool S (Fin 0) x) :
    ProbComp.eval ((ofDeterministic tm : MultiTapePTM k Bool S (Fin 0)).runConfigFrom
      (ProbComp.uniform Bool) (fun o => o.elim0) t cfg) =
      PMF.pure { cfg with tapes := tm.runFrom cfg.tapes t } := by
  have h := run_interpret_runConfigFrom_ofDeterministic tm (ProbComp.uniform Bool)
    (fun o => o.elim0) (fun q (s : Unit) => (fun a => (a, s)) <$> ProbComp.unifOracle q)
    (Probability.PMF.uniformOfFintype Bool)
    (fun s => by
      rw [OracleComp.run_interpret_stateless]
      exact congrArg (PMF.map (fun bit => (bit, s))) (ProbComp.eval_uniform Bool)) t cfg ()
  rw [OracleComp.run_interpret_stateless] at h
  have hout := congrArg (PMF.map Prod.fst) h
  rw [PMF.monad_map_eq_map, PMF.map_comp, PMF.pure_map] at hout
  change PMF.map id _ = _ at hout
  rw [PMF.map_id] at hout
  exact hout

/-- The coin-`false` run of `compile p` from the words `s`. -/
noncomputable def wordsRun (p : Prog k) (s : Store k) (t : ℕ) : Cfg k Bool p.State [] :=
  drun (compile p) (wordsCfg [] (some (compile p).initial) s []) t

/-- **The law of the configurations of the machine of a program** is the point mass at
the renamed run of `compile p`. -/
theorem configs_componentMachine (p : Prog k) (t : ℕ) (s : Store k) :
    (componentMachine p).configs t s = PMF.pure ((wordsRun p s t).mapState (Option.map p.stateEquiv)) := by
  unfold Circuit.ComponentMachine.configs
  rw [eval_runConfigFrom_ofDeterministic, PMF.pure_map]
  congr 1
  show (relabel (detOf (compile p)) p.stateEquiv).runFrom
      ((wordsCfg [] (some (compile p).initial) s []).mapState (Option.map p.stateEquiv)) t = _
  rw [runFrom_relabel, runFrom_detOf]
  rfl

/-- **Exact halting of the machine of a program**: from the words `s`, on every coin sequence,
halted after `exactTime p s` steps and live before. -/
theorem haltsExactly_componentMachine (p : Prog k) (hp : p.WF) (hc : p.CoinFree) (s : Store k) :
    (componentMachine p).HaltsExactly s (exactTime p s) := by
  have h := exactWords_compile p hp hc [] [] s
  refine ⟨fun c hc' => ?_, fun m hm c hc' => ?_⟩
  · rw [configs_componentMachine p, PMF.support_pure, Set.mem_singleton_iff] at hc'
    subst hc'
    simp [wordsRun, h.1.1]
  · rw [configs_componentMachine p, PMF.support_pure, Set.mem_singleton_iff] at hc'
    subst hc'
    have := h.1.2 m hm
    simpa [wordsRun] using this

/-- **The final configuration of the machine of a program**: after `exactTime p s` steps it holds
the words `run p s`, halted, with all heads at the start. -/
theorem configs_componentMachine_exactTime (p : Prog k) (hp : p.WF) (hc : p.CoinFree) (s : Store k) :
    (componentMachine p).configs (exactTime p s) s = PMF.pure (wordsCfg [] none (run p s) []) := by
  have h := exactWords_compile p hp hc [] [] s
  rw [configs_componentMachine p]
  unfold wordsRun
  rw [h.2]
  rfl


/-! ### Implementations from programs -/

/-- The store of a Component's zero inputs: its word lengths are those of every admissible input. -/
def canonStore (component : Circuit.Component) (k : ℕ) (ps : List ℕ) : Store k :=
  component.inputStore k ps (component.zeroInputs ps)

theorem sameLens_canonStore (component : Circuit.Component) {ps : List ℕ} {xs : List (List ℕ)}
    (h : component.Admissible ps xs) : SameLens (component.inputStore k ps xs) (canonStore component k ps) :=
  component.length_inputStore h.2.1 (component.shaped_zeroInputs ps)

theorem law_of_randAt_eq_zero (component : Circuit.Component) {ps : List ℕ} (h : component.randAt ps = 0)
    (xs : List (List ℕ)) : component.law ps xs = PMF.pure (component.meaning ps xs []) := by
  rw [Circuit.Component.law, h, Circuit.Component.uniformBits, PMF.pure_map]

/-! ### Moving the outputs past the parameter tapes

A Component machine leaves its outputs on the tapes after the parameter tapes
(`Circuit.Component.outputStore`). Programs are written for the outputs on the first tapes
(`Circuit.Component.outputStore0`); `relay component p` appends the copies of tape `j` to tape `#params + j`, for
`j` from the last output down to `0`, which put them in place (`run_relay_agree`). The copies cost
at most `#outputs · (2 maxLen + 3)` (`exactTime_relay_le`). -/

theorem maxLen_eq_of_sameLens {s s' : Store k} (h : SameLens s s') : maxLen s = maxLen s' := by
  simp only [maxLen, h _]

/-- Appends the copies of tape `j` to tape `d + j`, for `j = o - 1, …, 0`. -/
def relayAux (d : ℕ) : ℕ → Prog k → Prog k
  | 0, p => p
  | o + 1, p => relayAux d o (if h : d + o < k then .seq p (.prim (.copy ⟨d + o, h⟩ ⟨o, by omega⟩))
      else p)

/-- `p`, then the outputs moved past the parameter tapes. -/
def relay (component : Circuit.Component) (p : Prog k) : Prog k := relayAux component.params.length component.outputs.length p

/-- The store transformation of the copies. -/
def shiftS (d : ℕ) : ℕ → Store k → Store k
  | 0, s => s
  | o + 1, s => shiftS d o (if h : d + o < k then Function.update s ⟨d + o, h⟩ (s ⟨o, by omega⟩)
      else s)

theorem run_relayAux (d : ℕ) : ∀ (o : ℕ) (p : Prog k) (s : Store k),
    run (relayAux d o p) s = shiftS d o (run p s)
  | 0, _, _ => rfl
  | o + 1, p, s => by
    rw [relayAux, shiftS, run_relayAux d o]
    split_ifs <;> rfl

theorem shiftS_apply (d : ℕ) : ∀ (o : ℕ), d + o ≤ k → ∀ (s : Store k) (i : Fin k), d ≤ i.val →
    shiftS d o s i = if h : i.val - d < o then s ⟨i.val - d, by omega⟩ else s i
  | 0, _, _, _, _ => by simp [shiftS]
  | o + 1, hk, s, i, hi => by
    rw [shiftS, dif_pos (by omega), shiftS_apply d o (by omega) _ i hi]
    by_cases h1 : i.val - d < o
    · rw [dif_pos h1, dif_pos (by omega), Function.update_of_ne]
      intro h; have := congrArg Fin.val h; simp at this; omega
    · rw [dif_neg h1]
      by_cases h2 : i.val - d = o
      · rw [dif_pos (by omega)]
        have : i = ⟨d + o, by omega⟩ := Fin.ext (by simp; omega)
        rw [this, Function.update_self]
        congr 1; ext; simp
      · rw [dif_neg (by omega), Function.update_of_ne]
        intro h; have := congrArg Fin.val h; simp at this; omega

/-- **The outputs in place**: from the outputs on the first tapes, `relay` leaves them on the
tapes after the parameter tapes. -/
theorem run_relay_agree (component : Circuit.Component) (hk : component.params.length + component.outputs.length ≤ k)
    (p : Prog k) {ps : List ℕ} (hps : ps.length = component.params.length) (ys : List (List ℕ))
    (s : Store k) (hs : run p s = component.outputStore0 k ps ys) (i : Fin k) (hi : ps.length ≤ i.val) :
    run (relay component p) s i = component.outputStore k ps ys i := by
  rw [relay, run_relayAux, hs, shiftS_apply _ _ hk _ i (by omega)]
  have hw : (component.words ps component.outputs ys).length ≤ component.outputs.length := by
    simp [Circuit.Component.words]
  simp only [Circuit.Component.outputStore0, Circuit.Component.outputStore, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_map, hps]
  split_ifs with h
  · rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem le_exactTime_relayAux (d : ℕ) : ∀ (o : ℕ) (p : Prog k) (s : Store k),
    exactTime p s ≤ exactTime (relayAux d o p) s
  | 0, _, _ => le_rfl
  | o + 1, p, s => by
    rw [relayAux]
    refine le_trans ?_ (le_exactTime_relayAux d o _ s)
    split_ifs
    · exact le_exactTime_seq_left _ _ _
    · exact le_rfl

theorem exactTime_relayAux_le (d : ℕ) : ∀ (o : ℕ) (p : Prog k) (s : Store k),
    exactTime (relayAux d o p) s ≤ exactTime p s + o * (2 * maxLen (run p s) + 3)
  | 0, _, _ => by simp [relayAux]
  | o + 1, p, s => by
    rw [relayAux]
    refine (exactTime_relayAux_le d o _ s).trans ?_
    split_ifs with h
    · have hm : maxLen (run (.seq p (.prim (.copy ⟨d + o, h⟩ ⟨o, by omega⟩))) s) ≤
          maxLen (run p s) := by
        have := Prim.maxLen_apply (.copy ⟨d + o, h⟩ ⟨o, by omega⟩) (run p s) le_rfl
        simpa [run_seq, run_prim, Prim.grow] using this
      simp only [exactTime, Prim.pad]
      have := Nat.mul_le_mul_left o (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) 3)
      nlinarith
    · nlinarith

theorem exactTime_relay_le (component : Circuit.Component) (p : Prog k) (s : Store k) :
    exactTime (relay component p) s ≤ exactTime p s + component.outputs.length * (2 * maxLen (run p s) + 3) :=
  exactTime_relayAux_le _ _ _ _

theorem le_exactTime_relay (component : Circuit.Component) (p : Prog k) (s : Store k) :
    exactTime p s ≤ exactTime (relay component p) s :=
  le_exactTime_relayAux _ _ _ _

/-- The copies take the same time on stores of the same word lengths. -/
theorem exactTime_relayAux_congr (d : ℕ) : ∀ (o : ℕ) (p : Prog k) {s s' : Store k},
    exactTime p s = exactTime p s' → SameLens (run p s) (run p s') →
      exactTime (relayAux d o p) s = exactTime (relayAux d o p) s'
  | 0, _, _, _, h, _ => h
  | o + 1, p, s, s', h, hl => by
    rw [relayAux]
    split_ifs with hk
    · refine exactTime_relayAux_congr d o _ ?_ ?_
      · simp only [exactTime, h, maxLen_eq_of_sameLens hl]
      · exact (Obl.prim _).run_sameLens hl
    · exact exactTime_relayAux_congr d o p h hl

theorem exactTime_relay_congr (component : Circuit.Component) (p : Prog k) {s s' : Store k}
    (h : exactTime p s = exactTime p s') (hl : SameLens (run p s) (run p s')) :
    exactTime (relay component p) s = exactTime (relay component p) s' :=
  exactTime_relayAux_congr _ _ _ h hl

theorem wf_relayAux (d : ℕ) : ∀ (o : ℕ) {p : Prog k}, p.WF → (relayAux d o p).WF
  | 0, _, h => h
  | o + 1, p, h => by
    rw [relayAux]; split_ifs
    · exact wf_relayAux d o ⟨h, trivial⟩
    · exact wf_relayAux d o h

theorem coinFree_relayAux (d : ℕ) : ∀ (o : ℕ) {p : Prog k}, p.CoinFree → (relayAux d o p).CoinFree
  | 0, _, h => h
  | o + 1, p, h => by
    rw [relayAux]; split_ifs
    · exact coinFree_relayAux d o (by simp [CoinFree, coinFreeB] at h ⊢; exact h)
    · exact coinFree_relayAux d o h

theorem obl_relayAux (d : ℕ) : ∀ (o : ℕ) {p : Prog k}, p.Obl → (relayAux d o p).Obl
  | 0, _, h => h
  | o + 1, p, h => by
    rw [relayAux]; split_ifs
    · exact obl_relayAux d o (.seq h (.prim _))
    · exact obl_relayAux d o h

theorem wf_relay (component : Circuit.Component) {p : Prog k} (h : p.WF) : (relay component p).WF := wf_relayAux _ _ h
theorem coinFree_relay (component : Circuit.Component) {p : Prog k} (h : p.CoinFree) : (relay component p).CoinFree :=
  coinFree_relayAux _ _ h
theorem obl_relay (component : Circuit.Component) {p : Prog k} (h : p.Obl) : (relay component p).Obl := obl_relayAux _ _ h

/-! ### Every program charges for the words it starts from -/

/-- The first step of every path is a primitive or a coin, which sweeps all the words. -/
def charges : Prog k → Bool
  | prim _ | coin _ => true
  | seq p _ => charges p
  | ifBlank _ p q | ifBit _ p q => charges p && charges q
  | loop _ _ => false

theorem maxLen_le_exactTime : ∀ (p : Prog k), p.charges = true → ∀ s : Store k,
    2 * maxLen s + 3 ≤ exactTime p s
  | prim _, _, s => by simp [exactTime]
  | coin _, _, s => by simp [exactTime]
  | seq p q, h, s => (maxLen_le_exactTime p h s).trans (le_exactTime_seq_left _ _ _)
  | ifBlank i p q, h, s => by
    simp only [charges, Bool.and_eq_true] at h
    simp only [exactTime]
    split_ifs
    · have := maxLen_le_exactTime p h.1 s; omega
    · have := maxLen_le_exactTime q h.2 s; omega
  | ifBit i p q, h, s => by
    simp only [charges, Bool.and_eq_true] at h
    simp only [exactTime]
    split_ifs
    · have := maxLen_le_exactTime p h.1 s; omega
    · have := maxLen_le_exactTime q h.2 s; omega
  | loop _ _, h, _ => absurd h (by simp [charges])

/-- A run lengthens the words by at most its time. -/
theorem maxLen_run_le_add : ∀ (p : Prog k) (s : Store k), maxLen (run p s) ≤ maxLen s + exactTime p s
  | prim p, s => by
    have := Prim.maxLen_apply p s le_rfl
    have : p.grow ≤ 1 := by cases p <;> simp [Prim.grow]
    simp only [run_prim, exactTime]; omega
  | coin i, s => by
    have := maxLen_update_le s i [false] (L := maxLen s + 1) (by omega) (by simp)
    simp only [run, exactTime]; omega
  | seq p q, s => by
    have := maxLen_run_le_add p s
    have := maxLen_run_le_add q (run p s)
    simp only [run_seq, exactTime]; omega
  | ifBlank i p q, s => by
    simp only [run, exactTime]
    split_ifs
    · have := maxLen_run_le_add p s; omega
    · have := maxLen_run_le_add q s; omega
  | ifBit i p q, s => by
    simp only [run, exactTime]
    split_ifs
    · have := maxLen_run_le_add p s; omega
    · have := maxLen_run_le_add q s; omega
  | loop i body, s => by
    have hj : ∀ j ≤ (s i).length, maxLen ((roundStep i body)^[j] s) ≤ maxLen s +
        ∑ r ∈ Finset.range j, exactTime body (tailAt i ((roundStep i body)^[r] s)) := by
      intro j _
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply', Finset.sum_range_succ, roundStep]
        have := maxLen_run_le_add body (tailAt i ((roundStep i body)^[j] s))
        have := maxLen_tailAt i ((roundStep i body)^[j] s)
        have := ih (by omega)
        omega
    rw [run_loop_roundStep, exactTime_loop]
    have := hj _ le_rfl
    split_ifs with h0
    · rw [h0]; simp
    · refine this.trans (Nat.add_le_add_left ?_ _)
      refine le_trans (Finset.sum_le_sum fun r _ => ?_) (Nat.le_add_left _ 1)
      omega

/-- **The machine of a program implements a Component**: a coin-free, well-formed, oblivious program
that maps the input words of every admissible input of a deterministic Component to its output words on
the first tapes; `relay` moves them past the parameter tapes. -/
theorem implements_componentMachine (component : Circuit.Component) (p : Prog k) (hp : p.WF) (hc : p.CoinFree)
    (ho : p.Obl) (hrand : ∀ ps, component.randAt ps = 0)
    (hk : component.params.length + component.outputs.length ≤ k)
    (hrun : ∀ ps xs, component.Admissible ps xs →
      run p (component.inputStore k ps xs) = component.outputStore0 k ps (component.meaning ps xs [])) :
    (componentMachine (relay component p)).Implements component fun ps => exactTime (relay component p) (canonStore component k ps)
    where
  halts ps xs h := by
    rw [← (obl_relay component ho).exactTime_eq (sameLens_canonStore component h)]
    exact haltsExactly_componentMachine _ (wf_relay component hp) (coinFree_relay component hc) _
  correct ps xs h := by
    rw [← (obl_relay component ho).exactTime_eq (sameLens_canonStore component h),
      configs_componentMachine_exactTime _ (wf_relay component hp) (coinFree_relay component hc),
      law_of_randAt_eq_zero component (hrand ps), PMF.pure_map, PMF.pure_map]
    exact congrArg PMF.pure (Circuit.ComponentMachine.outView_wordsCfg_congr _ _ fun i hi =>
      run_relay_agree component hk p h.1 _ _ (hrun ps xs h) i hi)

/-- The description length of the machine of a program: `p.size` states on `k` tapes. -/
def descLenP (p : Prog k) : ℕ := 6 * p.size * 3 ^ k * Circuit.ComponentMachine.entryBits k p.size

theorem descLen_componentMachine (p : Prog k) : (componentMachine p).descLen = descLenP p := by
  simp only [Circuit.ComponentMachine.descLen, card_state, descLenP]

end Prog

end SigabaNeo.Tape
