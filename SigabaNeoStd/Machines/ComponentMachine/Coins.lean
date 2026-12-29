import SigabaNeoStd.Machines.ComponentMachine.Law

/-!
# Drawing fair coins onto a tape

`coinsM r t` draws one fair coin per cell of the word on tape `t` (the *template*) and writes
them, in order, on the blank tape `r`. It moves the heads of `r` and `t` right over the template,
writing a coin at each step, then back to the start: on a template of `n` cells it takes exactly
`2 n + 2` steps on every coin sequence (`exact_coinsM`), and the law of the word written on `r`
is the uniform law of `n` bits, the first coin first (`Component.uniformBits`).
-/

namespace SigabaNeo.ComponentMachines

open Cslib Turing MultiTapeMachine

variable {k : ℕ}

/-- The tape action of the coin machine: in state `q` (`false` forward, `true` back), reading the
cell `a` of the template. -/
def coinAct (r t : Fin k) (q : Bool) (a : Option Bool) (bit : Bool) : Turing.Action k Bool Bool :=
  match q, a with
  | false, some _ =>
    { inputTape := 0
      workTapes := fun i => if i = r then (some (some bit), 1) else if i = t then (none, 1)
        else (none, 0)
      output := none
      state := some false }
  | false, none =>
    { inputTape := 0
      workTapes := fun i => if i = r ∨ i = t then (none, -1) else (none, 0)
      output := none
      state := some true }
  | true, some _ =>
    { inputTape := 0
      workTapes := fun i => if i = r ∨ i = t then (none, -1) else (none, 0)
      output := none
      state := some true }
  | true, none =>
    { inputTape := 0
      workTapes := fun i => if i = r ∨ i = t then (none, 1) else (none, 0)
      output := none
      state := none }

/-- **The coin machine**: one fair coin on tape `r` per cell of tape `t`. -/
def coinsM (r t : Fin k) : PM k Bool where
  initial := false
  tr q _ w _ bit := .step (coinAct r t q (w t) bit) (fun _ => none) (fun _ => 0)

/-- The configuration with the words `s`, the heads of `r` and `t` at `p`, the others at `0`. -/
def pcfg (r t : Fin k) (q : Option Bool) (s : Store k) (p : ℤ) : Conf k Bool :=
  { tapes := ⟨q, 1, fun i => tapeOfList (s i), fun i => if i = r ∨ i = t then p else 0, []⟩ }

theorem pcfg_zero (r t : Fin k) (q : Option Bool) (s : Store k) : pcfg r t q s 0 = wcfg q s := by
  apply conf_ext
  simp only [pcfg, wcfg, wordsCfg]
  congr 1
  funext i
  split_ifs <;> rfl

variable {r t : Fin k}

theorem exec_pcfg (q : Bool) (s : Store k) (p : ℤ) (bit : Bool) :
    exec (coinsM r t) q (pcfg r t (some q) s p) bit =
      { tapes := (coinAct r t q (tapeOfList (s t) p) bit).apply
          (pcfg r t (some q) s p).tapes } := by
  apply conf_ext
  simp [exec, coinsM, pcfg, Config.step, Cfg.workTapeSymbols]

theorem tapeOfList_lt (w : List Bool) {p : ℕ} (hp : p < w.length) :
    ∃ b, tapeOfList w (p : ℤ) = some b :=
  ⟨w[p], by simp [List.getElem?_eq_getElem hp]⟩

theorem tapeOfList_ge (w : List Bool) {p : ℤ} (hp : (w.length : ℤ) ≤ p ∨ p < 0) :
    tapeOfList w p = none :=
  (tapeOfList_eq_none_iff w p).mpr (hp.elim Or.inr Or.inl)

/-- One forward step writes the coin `bit` after the `j` coins already written. -/
theorem exec_fwd (hrt : r ≠ t) (s : Store k) {j : ℕ} (hj : j < (s t).length)
    (hr : (s r).length = j) (bit : Bool) :
    exec (coinsM r t) false (pcfg r t (some false) s j) bit =
      pcfg r t (some false) (Function.update s r (s r ++ [bit])) (j + 1) := by
  rw [exec_pcfg]
  obtain ⟨b, hb⟩ := tapeOfList_lt (s t) hj
  rw [hb]
  apply conf_ext
  refine Cfg.ext rfl (by simp [pcfg, coinAct, Action.apply]) ?_ ?_
    (by simp [pcfg, coinAct, Action.apply])
  · funext i
    by_cases hi : i = r
    · subst hi
      simp only [pcfg, coinAct, Action.apply, ↓reduceIte, true_or, Function.update_self]
      rw [tapeOfList_append_single, hr]
    · by_cases hi' : i = t
      · subst hi'; simp [pcfg, coinAct, Action.apply, hi, Function.update_of_ne hi]
      · simp [pcfg, coinAct, Action.apply, hi, hi']
  · funext i
    by_cases hi : i = r
    · subst hi; simp [pcfg, coinAct, Action.apply]
    · by_cases hi' : i = t
      · subst hi'; simp [pcfg, coinAct, Action.apply, hi]
      · simp [pcfg, coinAct, Action.apply, hi, hi']

/-- At the end of the template the heads turn back. -/
theorem exec_turn (s : Store k) {j : ℕ} (hj : (s t).length = j) (bit : Bool) :
    exec (coinsM r t) false (pcfg r t (some false) s j) bit =
      pcfg r t (some true) s ((j : ℤ) - 1) := by
  rw [exec_pcfg, tapeOfList_ge (s t) (Or.inl (by rw [hj]))]
  apply conf_ext
  refine Cfg.ext rfl (by simp [pcfg, coinAct, Action.apply]) ?_ ?_
    (by simp [pcfg, coinAct, Action.apply])
  · funext i; by_cases hi : i = r ∨ i = t <;> simp [pcfg, coinAct, Action.apply, hi]
  · funext i
    by_cases hi : i = r ∨ i = t
    · simp only [pcfg, coinAct, Action.apply, hi, ↓reduceIte]; simp <;> omega
    · simp [pcfg, coinAct, Action.apply, hi]

/-- One backward step. -/
theorem exec_back (s : Store k) {p : ℤ} (hp0 : 0 ≤ p) (hp : p < (s t).length) (bit : Bool) :
    exec (coinsM r t) true (pcfg r t (some true) s p) bit = pcfg r t (some true) s (p - 1) := by
  rw [exec_pcfg]
  obtain ⟨b, hb⟩ := tapeOfList_lt (s t) (p := p.toNat) (by omega)
  rw [show ((p.toNat : ℕ) : ℤ) = p by omega] at hb
  rw [hb]
  apply conf_ext
  refine Cfg.ext rfl (by simp [pcfg, coinAct, Action.apply]) ?_ ?_
    (by simp [pcfg, coinAct, Action.apply])
  · funext i; by_cases hi : i = r ∨ i = t <;> simp [pcfg, coinAct, Action.apply, hi]
  · funext i
    by_cases hi : i = r ∨ i = t
    · simp only [pcfg, coinAct, Action.apply, hi, ↓reduceIte]; simp <;> omega
    · simp [pcfg, coinAct, Action.apply, hi]

/-- The last step, from cell `-1`, halts with the heads at the start. -/
theorem exec_last (s : Store k) (bit : Bool) :
    exec (coinsM r t) true (pcfg r t (some true) s (-1)) bit = wcfg none s := by
  rw [exec_pcfg, tapeOfList_ge (s t) (Or.inr (by omega)), ← pcfg_zero r t]
  apply conf_ext
  refine Cfg.ext rfl (by simp [pcfg, coinAct, Action.apply]) ?_ ?_
    (by simp [pcfg, coinAct, Action.apply])
  · funext i; by_cases hi : i = r ∨ i = t <;> simp [pcfg, coinAct, Action.apply, hi]
  · funext i
    by_cases hi : i = r ∨ i = t
    · simp only [pcfg, coinAct, Action.apply, hi, ↓reduceIte]; simp <;> omega
    · simp [pcfg, coinAct, Action.apply, hi]

/-! ### The law of the coins -/

/-- The uniform law of `n + 1` bits, drawing the last bit last. -/
theorem uniformBits_succ' (n : ℕ) :
    Circuit.Component.uniformBits (n + 1) = (Circuit.Component.uniformBits n).bind fun l =>
      (Probability.PMF.uniformOfFintype Bool).map fun b => l ++ [b] := by
  induction n with
  | zero =>
    simp only [Circuit.Component.uniformBits, ProbComp.eval_uniform, PMF.pure_bind, List.nil_append,
      PMF.pure_map]
    rw [← PMF.bind_pure_comp]
    rfl
  | succ n ih =>
    show (ProbComp.eval (ProbComp.uniform Bool)).bind
        (fun b => (Circuit.Component.uniformBits (n + 1)).map (b :: ·)) =
      ((ProbComp.eval (ProbComp.uniform Bool)).bind
        fun b => (Circuit.Component.uniformBits n).map (b :: ·)).bind _
    rw [ih, PMF.bind_bind]
    congr 1
    funext b
    rw [PMF.map_bind, PMF.bind_map]
    congr 1
    funext l
    simp only [Function.comp_apply, PMF.map_comp]
    rfl

theorem length_of_mem_uniformBits : ∀ (n : ℕ) (l : List Bool),
    l ∈ (Circuit.Component.uniformBits n).support → l.length = n
  | 0, l, h => by
    simp only [Circuit.Component.uniformBits, PMF.support_pure, Set.mem_singleton_iff] at h
    simp [h]
  | n + 1, l, h => by
    simp only [Circuit.Component.uniformBits, PMF.mem_support_bind_iff, PMF.support_map,
      Set.mem_image] at h
    obtain ⟨b, -, l', hl', rfl⟩ := h
    simp [length_of_mem_uniformBits n l' hl']

theorem law_fwd (hrt : r ≠ t) (s : Store k) (hr : s r = []) :
    ∀ j ≤ (s t).length, law (coinsM r t) j (pcfg r t (some false) s 0) =
      (Circuit.Component.uniformBits j).map fun l => pcfg r t (some false) (Function.update s r l) j
  | 0, _ => by
    simp only [law_zero, Circuit.Component.uniformBits, PMF.pure_map, Nat.cast_zero]
    congr 1
    rw [← hr, Function.update_eq_self]
  | j + 1, hj => by
    rw [law_add, law_fwd hrt s hr j (by omega), PMF.bind_map, uniformBits_succ', PMF.map_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun l hl => ?_
    have hlen : l.length = j := length_of_mem_uniformBits j l hl
    simp only [Function.comp_apply]
    rw [law_one _ rfl, PMF.map_comp]
    congr 1
    funext b
    simp only [Function.comp_apply]
    have := exec_fwd hrt (Function.update s r l) (j := j) (by simp [Function.update_of_ne hrt.symm]; omega)
      (by simp [hlen]) b
    rw [Function.update_idem] at this
    simpa using this

theorem law_back (s : Store k) :
    ∀ u ≤ (s t).length, law (coinsM r t) u (pcfg r t (some true) s ((s t).length - 1)) =
      PMF.pure (pcfg r t (some true) s ((s t).length - 1 - u))
  | 0, _ => by simp
  | u + 1, hu => by
    rw [law_add, law_back s u (by omega), PMF.pure_bind]
    refine law_one_det _ rfl fun bit => ?_
    rw [exec_back s (by omega) (by omega)]
    congr 1
    omega

theorem law_coins_mid (hrt : r ≠ t) (s : Store k) (hr : s r = []) :
    ∀ u ≤ (s t).length, law (coinsM r t) ((s t).length + 1 + u) (startCfg (coinsM r t) s) =
      (Circuit.Component.uniformBits (s t).length).map fun l =>
        pcfg r t (some true) (Function.update s r l) ((s t).length - 1 - u) := by
  intro u hu
  have hst : ∀ l, Function.update s r l t = s t := fun l => Function.update_of_ne hrt.symm _ _
  rw [law_add, law_add, show startCfg (coinsM r t) s = pcfg r t (some false) s 0 from
    (pcfg_zero r t _ s).symm, law_fwd hrt s hr _ le_rfl, PMF.bind_map, PMF.bind_bind]
  rw [← PMF.bind_pure_comp]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun l _ => ?_
  simp only [Function.comp_apply]
  rw [law_one_det _ rfl fun bit => exec_turn (Function.update s r l) (by rw [hst l]) bit, PMF.pure_bind]
  have := law_back (r := r) (t := t) (Function.update s r l) u (by rw [hst]; exact hu)
  rw [hst] at this
  exact this

/-- **The coin machine is exact**: on a template of `n` cells and a blank tape `r`, it takes
exactly `2 n + 2` steps and writes `n` uniform bits on `r`, the first coin first. -/
theorem exact_coinsM (hrt : r ≠ t) (s : Store k) (hr : s r = []) :
    Exact (coinsM r t) s (2 * (s t).length + 2)
      ((Circuit.Component.uniformBits (s t).length).map fun l => Function.update s r l) := by
  refine ⟨fun u hu c hc => ?_, ?_⟩
  · by_cases hu' : u ≤ (s t).length
    · rw [show startCfg (coinsM r t) s = pcfg r t (some false) s 0 from
        (pcfg_zero r t _ s).symm, law_fwd hrt s hr u hu'] at hc
      obtain ⟨l, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
      simp [pcfg]
    · obtain ⟨v, rfl⟩ : ∃ v, u = (s t).length + 1 + v := ⟨u - ((s t).length + 1), by omega⟩
      rw [law_coins_mid hrt s hr v (by omega)] at hc
      obtain ⟨l, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
      simp [pcfg]
  · rw [show 2 * (s t).length + 2 = ((s t).length + 1 + (s t).length) + 1 by omega, law_add,
      law_coins_mid hrt s hr _ le_rfl, PMF.bind_map, PMF.map_comp, ← PMF.bind_pure_comp]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun l _ => ?_
    simp only [Function.comp_apply]
    refine law_one_det _ rfl fun bit => ?_
    rw [show ((s t).length : ℤ) - 1 - (s t).length = -1 by omega]
    exact exec_last _ bit

end SigabaNeo.ComponentMachines
