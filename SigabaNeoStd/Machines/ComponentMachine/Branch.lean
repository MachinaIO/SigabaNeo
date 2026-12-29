import SigabaNeoStd.Machines.ComponentMachine.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Branch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapesView

/-!
# Deterministic machines with exact runs: branches and selected tapes

Every primitive of the tape language sweeps all tapes, so a program pays for the longest word on
any tape, parameter tapes included. To run in a time independent of a parameter it never needs,
a machine must not touch that tape at all. This file composes deterministic machines so that a
part of a machine sees only some tapes.

* `DetRun tm s T s'`: from the words `s`, `tm` halts after exactly `T` steps with the words `s'`.
* `detRun_prog`: the machine of a coin-free program.
* `detRun_branch_ne`, `detRun_branch_eq`: cslib's `MultiTapeTM.branch i tm₁ tm₂` reads tape `i`
  in one step and runs `tm₁` if its word is not empty, `tm₂` otherwise.
* `detRun_extend`: cslib's `MultiTapeTM.extendTapes e` runs a machine on the tapes selected by `e`
  and leaves every other tape alone.
* `implements_det`: a deterministic machine with exact runs whose final words agree with the
  outputs after the parameter tapes implements a deterministic Component.
-/

namespace SigabaNeo.ComponentMachines

open Cslib Turing SigabaNeo.Tape SigabaNeo.Tape.Prog

variable {k k' : ℕ} {S S₁ S₂ : Type}

/-- From the words `s`, `tm` halts after exactly `T` steps, holding the words `s'` with all heads at
the start. -/
def DetRun (tm : MultiTapeTM k Bool S) (s : Store k) (T : ℕ) (s' : Store k) : Prop :=
  tm.HaltsAt (wordsCfg [] (some tm.q₀) s []) T ∧
    tm.runFrom (wordsCfg [] (some tm.q₀) s []) T = wordsCfg [] none s' []

/-- The machine of a coin-free program. -/
theorem detRun_prog (p : Prog k) (hp : p.WF) (hc : p.CoinFree) (s : Store k) :
    DetRun (Exact.detOf (compile p)) s (exactTime p s) (run p s) :=
  compile_haltsAt p hp hc [] s []

section Branch

variable {i : Fin k} {tm₁ : MultiTapeTM k Bool S₁} {tm₂ : MultiTapeTM k Bool S₂}

theorem branch_runFrom_mapState {S : Type} {tm : MultiTapeTM k Bool S} {f : S → Option (S₁ ⊕ S₂)}
    (htr : ∀ q inp work, (MultiTapeTM.branch i tm₁ tm₂).tr (f q) inp work =
      { tm.tr q inp work with state := (tm.tr q inp work).state.map f })
    (cfg : Cfg k Bool S []) (n : ℕ) :
    (MultiTapeTM.branch i tm₁ tm₂).runFrom (cfg.mapState (Option.map f)) n =
      (tm.runFrom cfg n).mapState (Option.map f) := by
  refine (Function.Semiconj.iterate_right (fun c => ?_) n cfg).symm
  cases hq : c.state with
  | none => rw [MultiTapeTM.step_of_halt hq, MultiTapeTM.step_of_halt (by simp [hq])]
  | some q =>
    rw [MultiTapeTM.step_of_state hq, MultiTapeTM.step_of_state (q := f q) (by simp [hq]), htr]
    rfl

theorem branch_step_check (s : Store k) :
    (MultiTapeTM.branch i tm₁ tm₂).step (wordsCfg [] (some none) s []) =
      if s i = [] then (wordsCfg [] (some tm₂.q₀) s []).mapState (Option.map (some ∘ .inr))
      else (wordsCfg [] (some tm₁.q₀) s []).mapState (Option.map (some ∘ .inl)) := by
  have hsym : (wordsCfg [] (some (none : Option (S₁ ⊕ S₂))) s []).workTapeSymbols i =
      (s i).head? := by
    simp [Cfg.workTapeSymbols, wordsCfg, tapeOfList_zero]
  rw [MultiTapeTM.step_of_state rfl]
  simp only [MultiTapeTM.branch, MultiTapeTM.tr_ofTr, hsym]
  split_ifs with h
  · rw [h]
    refine Cfg.ext ?_ ?_ ?_ ?_ ?_ <;> simp [Action.apply, Cfg.mapState, wordsCfg]
  · obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil h
    rw [hl]
    refine Cfg.ext ?_ ?_ ?_ ?_ ?_ <;> simp [Action.apply, Cfg.mapState, wordsCfg]

theorem detRun_branch_of {S : Type} {tm : MultiTapeTM k Bool S} {f : S → Option (S₁ ⊕ S₂)}
    (htr : ∀ q inp work, (MultiTapeTM.branch i tm₁ tm₂).tr (f q) inp work =
      { tm.tr q inp work with state := (tm.tr q inp work).state.map f })
    {s s' : Store k} {T : ℕ}
    (hstep : (MultiTapeTM.branch i tm₁ tm₂).step (wordsCfg [] (some none) s []) =
      (wordsCfg [] (some tm.q₀) s []).mapState (Option.map f))
    (h : DetRun tm s T s') : DetRun (MultiTapeTM.branch i tm₁ tm₂) s (T + 1) s' := by
  have hrun : ∀ n, (MultiTapeTM.branch i tm₁ tm₂).runFrom
      (wordsCfg [] (some (MultiTapeTM.branch i tm₁ tm₂).q₀) s []) (n + 1) =
      (tm.runFrom (wordsCfg [] (some tm.q₀) s []) n).mapState (Option.map f) := by
    intro n
    rw [Nat.add_comm, MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one]
    exact (congrArg (fun c => (MultiTapeTM.branch i tm₁ tm₂).runFrom c n) hstep).trans
      (branch_runFrom_mapState htr _ n)
  refine ⟨⟨?_, fun m hm => ?_⟩, ?_⟩
  · rw [hrun]
    have := h.1.1
    simp only [Cfg.Halted] at this ⊢
    simp [Cfg.mapState, this]
  · rcases m with _ | m
    · simp [Cfg.Halted, wordsCfg, MultiTapeTM.runFrom]
    · rw [hrun]
      have := h.1.2 m (by omega)
      simp only [Cfg.Halted] at this ⊢
      simpa [Cfg.mapState] using this
  · rw [hrun, h.2]
    rfl

/-- On a non-empty word on tape `i`, the branch runs `tm₁`, one step later. -/
theorem detRun_branch_ne {s s' : Store k} {T : ℕ} (hs : s i ≠ []) (h : DetRun tm₁ s T s') :
    DetRun (MultiTapeTM.branch i tm₁ tm₂) s (T + 1) s' :=
  detRun_branch_of (f := some ∘ .inl) (fun _ _ _ => by simp [MultiTapeTM.branch])
    (by rw [branch_step_check, if_neg hs]) h

/-- On an empty word on tape `i`, the branch runs `tm₂`, one step later. -/
theorem detRun_branch_eq {s s' : Store k} {T : ℕ} (hs : s i = []) (h : DetRun tm₂ s T s') :
    DetRun (MultiTapeTM.branch i tm₁ tm₂) s (T + 1) s' :=
  detRun_branch_of (f := some ∘ .inr) (fun _ _ _ => by simp [MultiTapeTM.branch])
    (by rw [branch_step_check, if_pos hs]) h

end Branch

section Extend

/-- The words `v` on the tapes selected by `e`, the words `s` on the others. -/
def place (e : Fin k ↪ Fin k') (s : Store k') (v : Store k) : Store k' :=
  fun l => (MultiTapeTM.partialInv e l).elim (s l) v

theorem place_apply_embed (e : Fin k ↪ Fin k') (s : Store k') (v : Store k) (j : Fin k) :
    place e s v (e j) = v j := by
  simp [place]

theorem place_apply_of_not_mem (e : Fin k ↪ Fin k') (s : Store k') (v : Store k) {l : Fin k'}
    (hl : l ∉ Set.range e) : place e s v l = s l := by
  simp [place, MultiTapeTM.partialInv_eq_none e hl]

theorem viewCfg_wordsCfg (e : Fin k ↪ Fin k') (q : Option S) (s : Store k') :
    MultiTapeTM.viewCfg e (wordsCfg [] q s []) = wordsCfg [] q (fun j => s (e j)) [] := rfl

/-- **A machine on the tapes selected by `e`**: the other tapes keep their words. -/
theorem detRun_extend (e : Fin k ↪ Fin k') {tm : MultiTapeTM k Bool S} {s : Store k'} {T : ℕ}
    {v : Store k} (h : DetRun tm (fun j => s (e j)) T v) :
    DetRun (tm.extendTapes e) s T (place e s v) := by
  have hrun : ∀ n, (tm.extendTapes e).runFrom (wordsCfg [] (some (tm.extendTapes e).q₀) s []) n =
      MultiTapeTM.embed e (tm.runFrom (wordsCfg [] (some tm.q₀) (fun j => s (e j)) []) n)
        (fun l => tapeOfList (s l)) (fun _ => 0) := fun n => by
    rw [MultiTapeTM.runFrom_extendTapes]
    rfl
  refine ⟨⟨?_, fun m hm => ?_⟩, ?_⟩
  · rw [hrun]; exact h.1.1
  · rw [hrun]; exact h.1.2 m hm
  · rw [hrun, h.2]
    exact MultiTapeTM.embed_wordsCfg e (place_apply_embed e s v)
      fun l hl => place_apply_of_not_mem e s v hl

end Extend

/-- **A deterministic machine implementing a deterministic Component**: from every admissible input it
halts after exactly `steps ps` steps with words that agree with the outputs from the first tape
after the parameter tapes on. -/
theorem implements_det [Fintype S] (tm : MultiTapeTM k Bool S) (component : Circuit.Component)
    (steps : List ℕ → ℕ) (hrand : ∀ ps, component.randAt ps = 0)
    (h : ∀ ps xs, component.Admissible ps xs → ∃ s', DetRun tm (component.inputStore k ps xs) (steps ps) s' ∧
      ∀ i : Fin k, ps.length ≤ i.val → s' i = component.outputStore k ps (component.meaning ps xs []) i) :
    (toComponent (MultiTapePTM.ofDeterministic tm : PM k S)).Implements component steps := by
  refine implements_toComponent _ component _ fun ps xs hx => ?_
  obtain ⟨s', hd, ho⟩ := h ps xs hx
  refine ⟨PMF.pure s', Exact.ofDeterministic hd.1 hd.2, ?_⟩
  rw [law_of_randAt_eq_zero component (hrand ps), PMF.pure_map, PMF.pure_map]
  congr 1
  funext i
  simp only [cut, Function.comp]
  split_ifs with hi
  · exact ho i hi
  · rfl

/-- The machine of a coin-free program on the tapes selected by `e`. -/
theorem detRun_progE (e : Fin k' ↪ Fin k) (p : Prog k') (hp : p.WF) (hc : p.CoinFree)
    (s : Store k) :
    DetRun ((Exact.detOf (compile p)).extendTapes e) s (exactTime p (fun j => s (e j)))
      (place e s (run p (fun j => s (e j)))) :=
  detRun_extend e (detRun_prog p hp hc _)

/-- Admissible inputs have the word lengths of the zero inputs. -/
theorem sameLens_inputStore_canon (component : Circuit.Component) {ps : List ℕ} {xs : List (List ℕ)}
    (h : component.Admissible ps xs) : SameLens (component.inputStore k ps xs) (canon component k ps) :=
  component.length_inputStore h.2.1 (component.shaped_zeroInputs ps)

/-- **An oblivious program on the tapes selected by `e`** implements a deterministic Component: the other
tapes, never touched, are typically parameters the program does not need. -/
theorem implements_extend (component : Circuit.Component) (e : Fin k' ↪ Fin k) (p : Prog k') (hp : p.WF)
    (hc : p.CoinFree) (ho : p.Obl) (hrand : ∀ ps, component.randAt ps = 0)
    (hrun : ∀ ps xs, component.Admissible ps xs → ∀ i : Fin k, ps.length ≤ i.val →
      place e (component.inputStore k ps xs) (run p (fun j => component.inputStore k ps xs (e j))) i =
        component.outputStore k ps (component.meaning ps xs []) i) :
    (toComponent (MultiTapePTM.ofDeterministic ((Exact.detOf (compile p)).extendTapes e) :
      PM k p.State)).Implements component (fun ps => exactTime p (fun j => canon component k ps (e j))) := by
  refine implements_det _ component _ hrand fun ps xs hx => ⟨_, ?_, hrun ps xs hx⟩
  have := detRun_progE e p hp hc (component.inputStore k ps xs)
  rwa [ho.exactTime_eq (fun j => sameLens_inputStore_canon component hx (e j))] at this

/-! ### Hiding tapes

`hideLow k m d` maps the first `m` tapes of a machine with `k` tapes to the extra blank tapes
`k, …, k + m - 1` of a machine with `k + d` tapes, and every other tape to itself. A program run
through it sees blank words where the first `m` tapes of the outer machine hold parameters, and
never touches those. -/

/-- The first `m` tapes to the extra tapes, the others to themselves. -/
def hideLow (k m d : ℕ) (h : m ≤ d) : Fin k ↪ Fin (k + d) :=
  ⟨fun j => if hj : j.val < m then ⟨k + j.val, by omega⟩ else ⟨j.val, by omega⟩, fun a b hab => by
    simp only at hab
    split_ifs at hab with ha hb hb <;> simp only [Fin.mk.injEq] at hab <;> exact Fin.ext (by omega)⟩

theorem hideLow_val (k m d : ℕ) (h : m ≤ d) (j : Fin k) :
    (hideLow k m d h j).val = if j.val < m then k + j.val else j.val := by
  show (if hj : j.val < m then (⟨k + j.val, by omega⟩ : Fin (k + d)) else ⟨j.val, by omega⟩).val = _
  split_ifs <;> rfl

/-- Agreement of the admissible inputs with the zero inputs, seen through an embedding. -/
theorem agree_canon_comp (component : Circuit.Component) (e : Fin k' ↪ Fin k) {P : Finset (Fin k')}
    (hP : ∀ j ∈ P, ParamOrBlank component (e j).val) {ps : List ℕ} {xs : List (List ℕ)}
    (h : component.Admissible ps xs) :
    Agree P (fun j => component.inputStore k ps xs (e j)) (fun j => canon component k ps (e j)) := by
  have a := agree_canon component (P := P.map e) (fun i hi => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi; exact hP j hj) h
  exact ⟨fun j => a.1 (e j), fun j hj => a.2 (e j) (Finset.mem_map_of_mem e hj)⟩

/-! ### Clearing the first tapes after `relay` -/

/-- Appends the clearing of the tapes `j < o`. -/
def clearsAux : ℕ → Prog k → Prog k
  | 0, p => p
  | o + 1, p => clearsAux o (if h : o < k then .seq p (.prim (.clear ⟨o, h⟩)) else p)

/-- `relay`, then the first `#outputs` tapes cleared: the outputs only after the parameter tapes. -/
def relayC (component : Circuit.Component) (p : Prog k) : Prog k := clearsAux component.outputs.length (relay component p)

theorem run_clearsAux : ∀ (o : ℕ) (p : Prog k) (s : Store k) (i : Fin k),
    run (clearsAux o p) s i = if i.val < o then [] else run p s i
  | 0, p, s, i => by simp [clearsAux]
  | o + 1, p, s, i => by
    rw [clearsAux, run_clearsAux o]
    by_cases hk : o < k
    · rw [dif_pos hk]
      by_cases hi : i.val < o
      · rw [if_pos hi, if_pos (by omega)]
      · rw [if_neg hi, run_seq, run_prim]
        by_cases he : i.val = o
        · have : i = ⟨o, hk⟩ := Fin.ext he
          subst this; simp [Prim.apply]
        · rw [if_neg (by omega)]
          simp only [Prim.apply]
          exact Function.update_of_ne (fun h => he (by rw [h])) _ _
    · rw [dif_neg hk]
      have : i.val < o ↔ i.val < o + 1 := ⟨fun h => by omega, fun h => by omega⟩
      simp only [this]

theorem wf_clearsAux : ∀ (o : ℕ) {p : Prog k}, p.WF → (clearsAux o p).WF
  | 0, _, h => h
  | o + 1, p, h => by
    rw [clearsAux]; split_ifs
    · exact wf_clearsAux o ⟨h, trivial⟩
    · exact wf_clearsAux o h

theorem coinFree_clearsAux : ∀ (o : ℕ) {p : Prog k}, p.CoinFree → (clearsAux o p).CoinFree
  | 0, _, h => h
  | o + 1, p, h => by
    rw [clearsAux]; split_ifs
    · exact coinFree_clearsAux o (by simp [CoinFree, coinFreeB] at h ⊢; exact h)
    · exact coinFree_clearsAux o h

theorem le_exactTime_clearsAux : ∀ (o : ℕ) (p : Prog k) (s : Store k),
    exactTime p s ≤ exactTime (clearsAux o p) s
  | 0, _, _ => le_rfl
  | o + 1, p, s => by
    rw [clearsAux]
    refine le_trans ?_ (le_exactTime_clearsAux o _ s)
    split_ifs
    · exact le_exactTime_seq_left _ _ _
    · exact le_rfl

theorem exactTime_clearsAux_le : ∀ (o : ℕ) (p : Prog k) (s : Store k),
    exactTime (clearsAux o p) s ≤ exactTime p s + o * (2 * maxLen (run p s) + 3)
  | 0, _, _ => by simp [clearsAux]
  | o + 1, p, s => by
    rw [clearsAux]
    refine (exactTime_clearsAux_le o _ s).trans ?_
    split_ifs with h
    · have hm : maxLen (run (.seq p (.prim (.clear ⟨o, h⟩))) s) ≤ maxLen (run p s) := by
        have := Prim.maxLen_apply (.clear ⟨o, h⟩) (run p s) le_rfl
        simpa [run_seq, run_prim, Prim.grow] using this
      simp only [exactTime, Prim.pad]
      have := Nat.mul_le_mul_left o (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) 3)
      nlinarith
    · nlinarith

theorem exactTime_clearsAux_congr : ∀ (o : ℕ) (p : Prog k) {s s' : Store k},
    exactTime p s = exactTime p s' → SameLens (run p s) (run p s') →
      exactTime (clearsAux o p) s = exactTime (clearsAux o p) s'
  | 0, _, _, _, h, _ => h
  | o + 1, p, s, s', h, hl => by
    rw [clearsAux]
    split_ifs with hk
    · refine exactTime_clearsAux_congr o _ ?_ ?_
      · simp only [exactTime, h, maxLen_eq_of_sameLens hl]
      · exact (Obl.prim _).run_sameLens hl
    · exact exactTime_clearsAux_congr o p h hl

theorem sameLens_relayAux : ∀ (d o : ℕ) (p : Prog k) {s s' : Store k},
    SameLens (run p s) (run p s') → SameLens (run (relayAux d o p) s) (run (relayAux d o p) s')
  | _, 0, _, _, _, h => h
  | d, o + 1, p, s, s', h => by
    rw [relayAux]
    split_ifs
    · exact sameLens_relayAux d o _ ((Obl.prim _).run_sameLens h)
    · exact sameLens_relayAux d o p h

theorem wf_relayC (component : Circuit.Component) {p : Prog k} (h : p.WF) : (relayC component p).WF :=
  wf_clearsAux _ (wf_relay component h)

theorem coinFree_relayC (component : Circuit.Component) {p : Prog k} (h : p.CoinFree) : (relayC component p).CoinFree :=
  coinFree_clearsAux _ (coinFree_relay component h)

/-- The time of `relayC component p` on two stores is equal when that of `p` is and the words `p`
leaves have equal lengths. -/
theorem exactTime_relayC_congr (component : Circuit.Component) (p : Prog k) {s s' : Store k}
    (h : exactTime p s = exactTime p s') (hl : SameLens (run p s) (run p s')) :
    exactTime (relayC component p) s = exactTime (relayC component p) s' :=
  exactTime_clearsAux_congr _ _ (exactTime_relay_congr component p h hl)
    (sameLens_relayAux _ _ _ hl)

/-- **The outputs in place, and nothing before them**: from the outputs on the first tapes, with
at least as many parameter tapes as outputs. -/
theorem run_relayC (component : Circuit.Component) (hk : component.params.length + component.outputs.length ≤ k)
    (p : Prog k) {ps : List ℕ} (hps : ps.length = component.params.length) (ys : List (List ℕ))
    (s : Store k) (hs : run p s = component.outputStore0 k ps ys) (i : Fin k) :
    run (relayC component p) s i =
      if i.val < component.outputs.length then [] else if ps.length ≤ i.val then component.outputStore k ps ys i
      else run (relay component p) s i := by
  rw [relayC, run_clearsAux]
  split_ifs with h1 h2
  · rfl
  · exact run_relay_agree component hk p hps ys s hs i h2
  · rfl

theorem le_exactTime_relayC (component : Circuit.Component) (p : Prog k) (s : Store k) :
    exactTime p s ≤ exactTime (relayC component p) s :=
  (le_exactTime_relay component p s).trans (le_exactTime_clearsAux _ _ _)

theorem exactTime_relayC_le (component : Circuit.Component) {p : Prog k} (hch : p.charges = true) (s : Store k) :
    exactTime (relayC component p) s ≤ 30 * (component.outputs.length + 1) ^ 2 * exactTime p s := by
  have h1 := exactTime_clearsAux_le component.outputs.length (relay component p) s
  have h2 := exactTime_relay_le_mul component hch s
  have h3 := maxLen_run_le_add (relay component p) s
  have h4 := maxLen_le_exactTime p hch s
  set o := component.outputs.length
  set T := exactTime p s
  set R := exactTime (relay component p) s
  have h5 : o * (2 * maxLen (run (relay component p) s) + 3) ≤ o * (2 * (T + R) + T) :=
    Nat.mul_le_mul_left _ (by omega)
  have h6 : o * R ≤ o * ((5 * o + 1) * T) := Nat.mul_le_mul_left _ h2
  rw [relayC]
  nlinarith

theorem shiftS_apply_lt (d : ℕ) : ∀ (o : ℕ) (s : Store k) (i : Fin k), i.val < d →
    shiftS d o s i = s i
  | 0, _, _, _ => rfl
  | o + 1, s, i, hi => by
    rw [shiftS, shiftS_apply_lt d o _ i hi]
    split_ifs
    · exact Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega) _ _
    · rfl

/-- **Only the outputs, after the parameter tapes**: with at most as many outputs as parameters,
`relayC` leaves every tape before the outputs blank. -/
theorem run_relayC_eq (component : Circuit.Component) (hk : component.params.length + component.outputs.length ≤ k)
    (ho : component.outputs.length ≤ component.params.length)
    (p : Prog k) {ps : List ℕ} (hps : ps.length = component.params.length) (ys : List (List ℕ))
    (s : Store k) (hs : run p s = component.outputStore0 k ps ys) (i : Fin k) :
    run (relayC component p) s i = if ps.length ≤ i.val then component.outputStore k ps ys i else [] := by
  rw [run_relayC component hk p hps ys s hs i]
  split_ifs with h1 h2 h3 <;> try rfl
  · omega
  · rw [relay, run_relayAux, shiftS_apply_lt _ _ _ _ (by omega), hs]
    have hw : (component.words ps component.outputs ys).length ≤ component.outputs.length := by
      simp [Circuit.Component.words]
    simp only [Circuit.Component.outputStore0, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega)]; rfl

/-- **`relayC` through `hideLow`**: the words a program leaves through `relayC`, placed back
through `hideLow`, are the outputs after the parameter tapes, if the extra tapes are blank. -/
theorem place_hideLow_relayC (component : Circuit.Component) {k m d : ℕ} (hmd : m ≤ d)
    (hk : component.params.length + component.outputs.length ≤ k) (ho : component.outputs.length ≤ component.params.length)
    (hm : m ≤ component.params.length) (p : Prog k) {ps : List ℕ} (hps : ps.length = component.params.length)
    (ys : List (List ℕ)) (s0 : Store (k + d)) (hs0 : ∀ l : Fin (k + d), k ≤ l.val → s0 l = [])
    (s : Store k) (hs : run p s = component.outputStore0 k ps ys) (i : Fin (k + d))
    (hi : ps.length ≤ i.val) :
    place (hideLow k m d hmd) s0 (run (relayC component p) s) i = component.outputStore (k + d) ps ys i := by
  have hw : (component.words ps component.outputs ys).length ≤ component.outputs.length := by
    simp [Circuit.Component.words]
  have hnil : k ≤ i.val → component.outputStore (k + d) ps ys i = [] := fun h => by
    simp only [Circuit.Component.outputStore, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp; omega)]; rfl
  by_cases h1 : i.val < k
  · have he : hideLow k m d hmd ⟨i.val, h1⟩ = i := Fin.ext (by
      rw [hideLow_val, if_neg (by simp; omega)])
    rw [← he, place_apply_embed, run_relayC_eq component hk ho p hps ys s hs, if_pos (by simp; omega), he]
    rfl
  · rw [hnil (by omega)]
    by_cases h2 : i.val < k + m
    · have he : hideLow k m d hmd ⟨i.val - k, by omega⟩ = i := Fin.ext (by
        rw [hideLow_val, if_pos (by simp; omega)]; simp; omega)
      rw [← he, place_apply_embed, run_relayC_eq component hk ho p hps ys s hs, if_neg (by simp; omega)]
    · rw [place_apply_of_not_mem _ _ _ (fun hmem => by
        obtain ⟨j, hj⟩ := hmem
        have := hideLow_val k m d hmd j; rw [hj] at this; split_ifs at this <;> omega)]
      exact hs0 i (by omega)

end SigabaNeo.ComponentMachines
