import SigabaNeoStd.Machines.ComponentMachine.Coins
import SigabaNeoStd.Machines.Prog.ExactComponent

/-!
# Tape programs as exact phases, and implementations of Components

The tape language (`SigabaNeo.Tape.Prog`) compiles to fair-coin machines (`Prog.compile`); a
coin-free program is a deterministic machine whose exact halting step is `exactTime p s`
(`Prog.compile_haltsAt`). Here:

* `progM p`: that deterministic machine as an exact phase (`exact_progM`).
* `Agree P s s'`: the stores have words of equal lengths, and equal words on the tapes `P` (the
  *public* tapes, typically the parameters). `ObP P p`: the exact time of `p` and the public words
  it produces depend only on the lengths of the words and the public words (`ObP.agree`). A bit
  branch on a public tape may choose between any programs; a bit branch on another tape must
  choose between programs that take the same time and agree on the public tapes (`crossOK`), e.g.
  oblivious programs with the same skeleton that leave the public tapes alone (`crossOK_of_obl`).
* `implements_prog`: a coin-free program implements a deterministic Component when its exact time depends
  only on the parameters (`ObP` with public tapes among the parameter tapes) and it maps the
  input words to the output words.
* `implements_prog_direct` uses the same time argument when the program already leaves the
  outputs after the parameter tapes. Its exact time then includes only the program itself.
* `implements_coins`: a coin-free program `pre`, the coin machine, then a coin-free program
  `post` implement a randomized Component.
-/

namespace SigabaNeo.ComponentMachines

open Cslib Turing SigabaNeo.Tape SigabaNeo.Tape.Prog

variable {k : ℕ}

/-! ### Programs as exact phases -/

/-- The deterministic machine of a program. -/
noncomputable def progM (p : Prog k) : PM k p.State :=
  MultiTapePTM.ofDeterministic (Exact.detOf (compile p))

theorem exact_progM (p : Prog k) (hp : p.WF) (hc : p.CoinFree) (s : Store k) :
    Exact (progM p) s (exactTime p s) (PMF.pure (run p s)) :=
  Exact.ofDeterministic (compile_haltsAt p hp hc [] s []).1 (compile_haltsAt p hp hc [] s []).2

/-! ### Public tapes -/

/-- Equal word lengths, and equal words on the public tapes `P`. -/
def Agree (P : Finset (Fin k)) (s s' : Store k) : Prop := SameLens s s' ∧ ∀ i ∈ P, s i = s' i

theorem Agree.refl (P : Finset (Fin k)) (s : Store k) : Agree P s s := ⟨SameLens.refl s, fun _ _ => rfl⟩

theorem Agree.symm {P : Finset (Fin k)} {s s' : Store k} (h : Agree P s s') : Agree P s' s :=
  ⟨fun i => (h.1 i).symm, fun i hi => (h.2 i hi).symm⟩

theorem Agree.tailAt {P : Finset (Fin k)} {s s' : Store k} (h : Agree P s s') (i : Fin k) :
    Agree P (tailAt i s) (tailAt i s') := by
  refine ⟨h.1.tailAt i, fun t ht => ?_⟩
  by_cases hti : t = i
  · subst hti; simp [Tape.tailAt, h.2 t ht]
  · simp [Tape.tailAt, Function.update_of_ne hti, h.2 t ht]

theorem Agree.update {P : Finset (Fin k)} {s s' : Store k} (h : Agree P s s') {i : Fin k}
    (hi : i ∉ P) {a b : List Bool} (hab : a.length = b.length) :
    Agree P (Function.update s i a) (Function.update s' i b) := by
  refine ⟨h.1.update i hab, fun t ht => ?_⟩
  have : t ≠ i := fun e => hi (e ▸ ht)
  simp [Function.update_of_ne this, h.2 t ht]

/-- Two programs take the same time and agree on the public tapes from agreeing stores. -/
def CrossOK (P : Finset (Fin k)) (p q : Prog k) : Prop :=
  ∀ s s', Agree P s s' → exactTime p s = exactTime q s' ∧ Agree P (run p s) (run q s')

/-- **Programs whose exact time depends only on word lengths and public words.** -/
inductive ObP (P : Finset (Fin k)) : Prog k → Prop
  | prim (p : Prim k) : (∀ s s', Agree P s s' → Agree P (p.apply s) (p.apply s')) → ObP P (.prim p)
  | seq {p q : Prog k} : ObP P p → ObP P q → ObP P (.seq p q)
  | ifBlank (i : Fin k) {p q : Prog k} : ObP P p → ObP P q → ObP P (.ifBlank i p q)
  | ifBitP (i : Fin k) {p q : Prog k} : i ∈ P → ObP P p → ObP P q → ObP P (.ifBit i p q)
  | ifBitX (i : Fin k) {p q : Prog k} : ObP P p → ObP P q → CrossOK P p q →
      ObP P (.ifBit i p q)
  | loop (i : Fin k) {body : Prog k} : ObP P body → ObP P (.loop i body)

theorem ObP.agree {P : Finset (Fin k)} {p : Prog k} (hp : ObP P p) :
    ∀ {s s' : Store k}, Agree P s s' →
      exactTime p s = exactTime p s' ∧ Agree P (run p s) (run p s') := by
  induction hp with
  | prim p h =>
    intro s s' hs
    exact ⟨by simp only [exactTime, hs.1.maxLen_eq], h s s' hs⟩
  | seq _ _ ih₁ ih₂ =>
    intro s s' hs
    obtain ⟨e₁, a₁⟩ := ih₁ hs
    obtain ⟨e₂, a₂⟩ := ih₂ a₁
    exact ⟨by simp only [exactTime, e₁, e₂], a₂⟩
  | ifBlank i _ _ ih₁ ih₂ =>
    intro s s' hs
    simp only [run_ifBlank, exactTime_ifBlank, hs.1.nil_iff i]
    split_ifs
    · obtain ⟨e, a⟩ := ih₁ hs; exact ⟨by rw [e], a⟩
    · obtain ⟨e, a⟩ := ih₂ hs; exact ⟨by rw [e], a⟩
  | ifBitP i hi _ _ ih₁ ih₂ =>
    intro s s' hs
    simp only [run_ifBit, exactTime_ifBit, hs.2 i hi]
    split_ifs
    · obtain ⟨e, a⟩ := ih₁ hs; exact ⟨by rw [e], a⟩
    · obtain ⟨e, a⟩ := ih₂ hs; exact ⟨by rw [e], a⟩
  | ifBitX i _ _ hx ih₁ ih₂ =>
    intro s s' hs
    simp only [run_ifBit, exactTime_ifBit]
    split_ifs
    · obtain ⟨e, a⟩ := ih₁ hs; exact ⟨by rw [e], a⟩
    · obtain ⟨e, a⟩ := hx s s' hs; exact ⟨by rw [e], a⟩
    · obtain ⟨e, a⟩ := hx s' s hs.symm; exact ⟨by rw [e], a.symm⟩
    · obtain ⟨e, a⟩ := ih₂ hs; exact ⟨by rw [e], a⟩
  | @loop i body _ ih =>
    intro s s' hs
    have hiter : ∀ m, Agree P ((roundStep i body)^[m] s) ((roundStep i body)^[m] s') := by
      intro m
      induction m with
      | zero => exact hs
      | succ m ihm =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact (ih (ihm.tailAt i)).2
    refine ⟨?_, by rw [run_loop_roundStep, run_loop_roundStep, ← hs.1 i]; exact hiter _⟩
    rw [exactTime_loop, exactTime_loop, ← hs.1 i]
    simp only [hs.1.nil_iff i]
    split_ifs
    · rfl
    · congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [(hiter m).1.maxLen_eq, (ih ((hiter m).tailAt i)).1]

/-- A primitive that writes no public tape keeps stores agreeing. -/
theorem Prim.agree_of_writes {P : Finset (Fin k)} (p : Prim k) (h : ∀ t ∈ p.writes, t ∉ P) :
    ∀ s s', Agree P s s' → Agree P (p.apply s) (p.apply s') := by
  intro s s' hs
  refine ⟨Prim.sameLens_apply rfl hs.1, fun t ht => ?_⟩
  have hw : t ∉ p.writes := fun hw => h t hw ht
  rw [p.apply_of_not_mem s hw, p.apply_of_not_mem s' hw, hs.2 t ht]

/-- An oblivious program that writes no public tape. -/
theorem crossOK_of_obl {P : Finset (Fin k)} {p q : Prog k} (hp : Obl p) (hq : Obl q)
    (hpq : p.skel = q.skel) (hcp : p.CoinFree) (hcq : q.CoinFree)
    (hPp : ∀ t ∈ P, p.Preserves t) (hPq : ∀ t ∈ P, q.Preserves t) : CrossOK P p q := by
  intro s s' hs
  obtain ⟨l, e⟩ := hp.sameLens hq hpq hs.1
  refine ⟨e, l, fun t ht => ?_⟩
  rw [run_eq_of_preserves p hcp (hPp t ht), run_eq_of_preserves q hcq (hPq t ht), hs.2 t ht]

/-- An oblivious program that writes no public tape is `ObP`. -/
theorem ObP.of_obl {P : Finset (Fin k)} {p : Prog k} (hp : Obl p) (hc : p.CoinFree)
    (hP : ∀ t ∈ P, p.Preserves t) : ObP P p := by
  induction hp with
  | prim p =>
    exact .prim p (Prim.agree_of_writes p fun t hw ht => hP t ht hw)
  | coin i => exact absurd hc (by simp [CoinFree, coinFreeB])
  | seq _ _ ih₁ ih₂ =>
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    exact .seq (ih₁ hc.1 fun t ht => (hP t ht).1) (ih₂ hc.2 fun t ht => (hP t ht).2)
  | ifBlank i _ _ ih₁ ih₂ =>
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    exact .ifBlank i (ih₁ hc.1 fun t ht => (hP t ht).1) (ih₂ hc.2 fun t ht => (hP t ht).2)
  | ifBit i h₁ h₂ e ih₁ ih₂ =>
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    exact .ifBitX i (ih₁ hc.1 fun t ht => (hP t ht).1) (ih₂ hc.2 fun t ht => (hP t ht).2)
      (crossOK_of_obl h₁ h₂ e hc.1 hc.2 (fun t ht => (hP t ht).1) fun t ht => (hP t ht).2)
  | loop i _ ih =>
    exact .loop i (ih hc fun t ht => (hP t ht).2)

/-! ### Implementations of deterministic Components -/

section Component

variable (component : Circuit.Component)

/-- The store of a Component's zero inputs, whose word lengths are those of every admissible input. -/
def canon (k : ℕ) (ps : List ℕ) : Store k := component.inputStore k ps (component.zeroInputs ps)

/-- The tapes that hold the same word for all admissible inputs: the parameter tapes and the
tapes after the inputs (blank). -/
def ParamOrBlank (i : ℕ) : Prop :=
  i < component.params.length ∨ component.params.length + component.inputs.length ≤ i

theorem length_words_of_shaped {ps : List ℕ} {ports : List Circuit.Port} {xs : List (List ℕ)}
    (h : component.Shaped ps ports xs) : (component.words ps ports xs).length = ports.length := by
  simp [Circuit.Component.words, h.1]

/-- Admissible inputs agree with the zero inputs on the parameter tapes and the blank tapes. -/
theorem agree_canon {P : Finset (Fin k)} (hP : ∀ i ∈ P, ParamOrBlank component i.val)
    {ps : List ℕ} {xs : List (List ℕ)} (h : component.Admissible ps xs) :
    Agree P (component.inputStore k ps xs) (canon component k ps) := by
  refine ⟨component.length_inputStore h.2.1 (component.shaped_zeroInputs ps), fun i hi => ?_⟩
  rcases hP i hi with hlt | hge
  · have hlt : i.val < (ps.map fun p => Circuit.Component.bitsBE (Nat.size p) p).length := by
      rw [List.length_map, h.1]; exact hlt
    simp only [canon, Circuit.Component.inputStore, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hlt]
  · have h1 := length_words_of_shaped component h.2.1
    have h2 := length_words_of_shaped component (component.shaped_zeroInputs ps)
    simp only [canon, Circuit.Component.inputStore, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp [h1, h.1]; omega),
      List.getElem?_eq_none (by simp [h2, h.1]; omega)]

theorem law_of_randAt_eq_zero {ps : List ℕ} (h : component.randAt ps = 0) (xs : List (List ℕ)) :
    component.law ps xs = PMF.pure (component.meaning ps xs []) := by
  rw [Circuit.Component.law, h, Circuit.Component.uniformBits, PMF.pure_map]

/-- **A program implementing a deterministic Component**: `p` leaves the outputs on the first tapes
(`Circuit.Component.outputStore0`); the machine is that of `relay component p`. -/
theorem implements_prog (p : Prog k) (hp : p.WF) (hc : p.CoinFree) {P : Finset (Fin k)}
    (hP : ∀ i ∈ P, ParamOrBlank component i.val) (ho : ObP P p) (hrand : ∀ ps, component.randAt ps = 0)
    (hk : component.params.length + component.outputs.length ≤ k)
    (hrun : ∀ ps xs, component.Admissible ps xs →
      run p (component.inputStore k ps xs) = component.outputStore0 k ps (component.meaning ps xs [])) :
    (toComponent (progM (relay component p))).Implements component fun ps => exactTime (relay component p) (canon component k ps) := by
  refine implements_toComponent _ component _ fun ps xs hx =>
    ⟨PMF.pure (run (relay component p) (component.inputStore k ps xs)), ?_, ?_⟩
  · have hA := ho.agree (agree_canon component hP hx)
    rw [← exactTime_relay_congr component p hA.1 hA.2.1]
    exact exact_progM _ (wf_relay component hp) (coinFree_relay component hc) _
  · rw [law_of_randAt_eq_zero component (hrand ps), PMF.pure_map, PMF.pure_map]
    congr 1
    funext i
    simp only [cut, Function.comp]
    split_ifs with hi
    · exact run_relay_agree component hk p hx.1 _ _ (hrun ps xs hx) i hi
    · rfl

/-- A deterministic program that writes the final `Circuit.Component.outputStore` implements its Component
directly. The program's exact time on the canonical input is its cost for every admissible input. -/
theorem implements_prog_direct (p : Prog k) (hp : p.WF) (hc : p.CoinFree)
    {P : Finset (Fin k)}
    (hP : ∀ i ∈ P, ParamOrBlank component i.val) (ho : ObP P p) (hrand : ∀ ps, component.randAt ps = 0)
    (hrun : ∀ ps xs, component.Admissible ps xs →
      run p (component.inputStore k ps xs) = component.outputStore k ps (component.meaning ps xs [])) :
    (toComponent (progM p)).Implements component fun ps => exactTime p (canon component k ps) := by
  refine implements_toComponent _ component _ fun ps xs hx =>
    ⟨PMF.pure (run p (component.inputStore k ps xs)), ?_, ?_⟩
  · have hA := ho.agree (agree_canon component hP hx)
    rw [← hA.1]
    exact exact_progM _ hp hc _
  · rw [law_of_randAt_eq_zero component (hrand ps), PMF.pure_map, PMF.pure_map, hrun ps xs hx]
    rfl

/-! ### Implementations of randomized Components -/

/-- The machine of a randomized Component: `pre`, the coin machine, `post`. -/
noncomputable def coinsMachine (pre : Prog k) (r t : Fin k) (post : Prog k) :
    PM k (pre.State ⊕ (Bool ⊕ post.State)) :=
  (progM pre).seq ((coinsM r t).seq (progM post))

/-- The exact time of the machine of a randomized Component. -/
def coinsSteps (pre : Prog k) (r t : Fin k) (post : Prog k) (ps : List ℕ) : ℕ :=
  exactTime pre (canon component k ps) + (2 * component.randAt ps + 2) +
    exactTime post (Function.update (run pre (canon component k ps)) r
      (List.replicate (component.randAt ps) false))

/-- **A randomized Component**: `pre` leaves the tape `r` blank and a template of `rand` cells on tape
`t`; the coin machine draws the coins onto `r`; `post` maps them to the outputs on the first tapes,
and `relay` moves them past the parameter tapes. -/
theorem implements_coins (pre post : Prog k) {r t : Fin k} (hrt : r ≠ t)
    (hpre : pre.WF) (hcpre : pre.CoinFree) (hpost : post.WF) (hcpost : post.CoinFree)
    {P : Finset (Fin k)} (hP : ∀ i ∈ P, ParamOrBlank component i.val) (hrP : r ∉ P)
    (hopre : ObP P pre) (hopost : ObP P post)
    (hk : component.params.length + component.outputs.length ≤ k)
    (hr : ∀ ps xs, component.Admissible ps xs → run pre (component.inputStore k ps xs) r = [])
    (ht : ∀ ps xs, component.Admissible ps xs →
      (run pre (component.inputStore k ps xs) t).length = component.randAt ps)
    (hrun : ∀ ps xs, component.Admissible ps xs → ∀ l : List Bool, l.length = component.randAt ps →
      run post (Function.update (run pre (component.inputStore k ps xs)) r l) =
        component.outputStore0 k ps (component.meaning ps xs l)) :
    (toComponent (coinsMachine pre r t (relay component post))).Implements component
      (coinsSteps component pre r t (relay component post)) := by
  refine implements_toComponent _ component _ fun ps xs hx => ?_
  have ha := agree_canon component hP hx (k := k)
  obtain ⟨e₁, a₁⟩ := hopre.agree ha
  set s₁ := run pre (component.inputStore k ps xs)
  have hpre' := exact_progM pre hpre hcpre (component.inputStore k ps xs)
  rw [e₁] at hpre'
  refine ⟨(PMF.pure s₁).bind fun s => ((Circuit.Component.uniformBits (component.randAt ps)).map
    fun l => Function.update s r l).bind fun s => PMF.pure (run (relay component post) s), ?_, ?_⟩
  · unfold coinsSteps coinsMachine
    rw [Nat.add_assoc]
    refine hpre'.seq fun s hs => ?_
    rw [PMF.support_pure, Set.mem_singleton_iff] at hs
    subst hs
    have hc := exact_coinsM hrt s₁ (hr ps xs hx)
    rw [ht ps xs hx] at hc
    refine hc.seq fun s hs => ?_
    obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    have hlen := length_of_mem_uniformBits _ l hl
    have hag : Agree P (Function.update s₁ r l) (Function.update (run pre (canon component k ps)) r
        (List.replicate (component.randAt ps) false)) := a₁.update hrP (by simp [hlen])
    have hA := hopost.agree hag
    rw [← exactTime_relay_congr component post hA.1 hA.2.1]
    exact exact_progM _ (wf_relay component hpost) (coinFree_relay component hcpost) _
  · rw [PMF.pure_bind, PMF.bind_map, PMF.map_bind,
      show component.law ps xs = (Circuit.Component.uniformBits (component.randAt ps)).map (component.meaning ps xs) from rfl,
      PMF.map_comp, ← PMF.bind_pure_comp]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun l hl => ?_
    simp only [Function.comp_apply, PMF.pure_map]
    congr 1
    funext i
    simp only [cut]
    split_ifs with hi
    · exact run_relay_agree component hk post hx.1 _ _
        (hrun ps xs hx l (length_of_mem_uniformBits _ l hl)) i hi
    · rfl

end Component

end SigabaNeo.ComponentMachines
