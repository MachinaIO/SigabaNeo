import SigabaNeo.Trusted.Machine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape

/-!
# Bounded finite maps on explicit fair-coin machines

The first transitions collect a logical tape. The machine then reads the input to its
right boundary and emits a bit at a time. In a fixed profile the complete map can live
in finite control. This is a nonuniform reference construction with potentially
exponential description length. The clock counts transitions, not description bits.

Fixed runs use the same renamed states and transition table as `Machine.run`.
The observable pair records whether the machine halted and the output tape.
-/

namespace AdvancedEncryption.ExpLUT.Practical.FiniteTM

open SigabaNeo Cslib Cslib.Probability Turing Turing.MultiTapeMachine Turing.MultiTapeTM
noncomputable section

private abbrev Word (k : ℕ) := ↥(Machine.shortWords k)
private abbrev Control (i m o : ℕ) := (Word i × Word m) ⊕ Word o
private def pack (k : ℕ) (w : List Bool) : Word k :=
  ⟨w.take k, Machine.mem_shortWords (by simp)⟩

private theorem val_pack {w : List Bool} {k : ℕ} (h : w.length ≤ k) :
    (pack k w).val = w := List.take_of_length_le h

variable {i m o : ℕ}

private def readQ (x c : List Bool) : Control i m o := .inl (pack i x, pack m c)
private def emitQ (out : List Bool) : Control i m o := .inr (pack o out)
private abbrev Index (i m o : ℕ) := Fin (Nat.card (Control i m o))
private def code : Control i m o ≃ Index i m o := Finite.equivFin _

private def instr (d : SignType) (b : Option Bool) (q : Option (Control i m o)) :
    Turing.Action 0 Bool (Index i m o) :=
  ⟨d, Fin.elim0, b, q.map code⟩

private def transition (f : List Bool → List Bool → List Bool)
    (q : Control i m o) (sym : Option Bool) (bit : Bool) :
    Turing.Action 0 Bool (Index i m o) :=
  match q with
  | .inl (x, c) =>
    if c.val.length < m then instr 0 none (some (readQ x.val (c.val ++ [bit])))
    else match sym with
    | none => instr 0 none (some (emitQ (f x.val c.val)))
    | some b =>
      if x.val.length < i then instr 1 none (some (readQ (x.val ++ [b]) c.val))
      else instr 0 none none
  | .inr y =>
    match y.val with
    | [] => instr 0 none none
    | b :: rest => instr 0 (some b) (some (emitQ rest))

private def table (i m o : ℕ) (f : List Bool → List Bool → List Bool) :
    MultiTapePTM 0 Bool (Index i m o) (Fin 0) where
  initial := code (readQ [] [])
  tr q sym _ _ bit := .step (transition f (code.symm q) sym bit) Fin.elim0 Fin.elim0

/-- A finite transition table for a bounded map. Oversized inputs halt with no output.
The two extra steps detect the input boundary and halt after the last output bit. -/
def compile (inputBound coinCount outputBound : ℕ) (f : List Bool → List Bool → List Bool) :
    Machine :=
  ⟨0, Nat.card (Control inputBound coinCount outputBound),
   table inputBound coinCount outputBound f, coinCount + inputBound + outputBound + 2⟩

/-- Observe halting and output after replaying the given saved tape on the actual machine. -/
def replay (A : Machine) (x tape : List Bool) : ProbComp (Bool × List Bool) :=
  (fun final => (final.tapes.state.isNone, final.tapes.output)) <$>
    A.machine.runConfigFromCoins (spec := unifSpec) (fun q => q.elim0)
      tape (A.machine.initialConfig x)

private def cfg (x : List Bool) (q : Option (Control i m o)) (j : ℕ) (out : List Bool)
    (h : j ≤ x.length) : Config 0 Bool (Index i m o) (Fin 0) x where
  tapes := ⟨q.map code, ⟨j + 1, by omega⟩, Fin.elim0, Fin.elim0, out⟩
  channels := Fin.elim0

private def play (f : List Bool → List Bool → List Bool) {x : List Bool}
    (tape : List Bool) (z : Config 0 Bool (Index i m o) (Fin 0) x) :=
  (table i m o f).runConfigFromCoins (spec := unifSpec) (fun q => q.elim0) tape z

variable (f : List Bool → List Bool → List Bool) {x : List Bool}

private theorem step (q : Control i m o) (j : ℕ) (out : List Bool) (h : j ≤ x.length)
    (bit : Bool) (tape : List Bool) :
    play f (bit :: tape) (cfg x (some q) j out h) =
      play f tape ((cfg x (some q) j out h).step
        (transition f q (cfg x (some q) j out h).tapes.inputSymbol bit) Fin.elim0 Fin.elim0) := by
  unfold play
  rw [MultiTapePTM.runConfigFromCoins_cons]
  simp only [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom,
    show (cfg x (some q) j out h).tapes.state = some (code q) from rfl,
    map_pure, pure_bind, table, Equiv.symm_apply_apply]

private theorem stay (q : Control i m o) (j : ℕ) (out : List Bool) (h : j ≤ x.length)
    (b : Option Bool) (q' : Option (Control i m o)) :
    (cfg x (some q) j out h).step (instr 0 b q') Fin.elim0 Fin.elim0 =
      cfg x q' j (out ++ b.toList) h := by
  refine Config.ext ?_ (funext fun a => a.elim0)
  exact Cfg.ext_zero_tapes rfl (by simp [Config.step, cfg, instr, Turing.Action.apply]) rfl

private theorem advance (q : Control i m o) (j : ℕ) (h : j < x.length)
    (q' : Option (Control i m o)) :
    (cfg x (some q) j [] (by omega)).step (instr 1 none q') Fin.elim0 Fin.elim0 =
      cfg x q' (j + 1) [] h := by
  refine Config.ext ?_ (funext fun a => a.elim0)
  refine Cfg.ext_zero_tapes rfl ?_ rfl
  apply Fin.ext
  change (moveInputPos _ .pos).val = j + 1 + 1
  rw [moveInputPos_pos_of_ne_right _ (by simp only [cfg]; omega)]
  rfl

private theorem emit (rest out tape : List Bool) (ho : rest.length ≤ o)
    (ht : rest.length + 1 ≤ tape.length) :
    play (i := i) (m := m) (o := o) f tape
      (cfg x (some (emitQ rest)) x.length out le_rfl) =
      pure (cfg x none x.length (out ++ rest) le_rfl) := by
  induction rest generalizing out tape with
  | nil =>
    cases tape with
    | nil => simp at ht
    | cons bit tape =>
      rw [step]
      simp only [emitQ, transition, val_pack ho, stay, Option.toList_none, List.append_nil]
      exact MultiTapePTM.runConfigFromCoins_halted _ _ _ _ rfl
  | cons b rest ih =>
    cases tape with
    | nil => simp at ht
    | cons bit tape =>
      rw [step]
      simp only [emitQ, transition, val_pack ho, stay, Option.toList_some]
      simp only [List.length_cons] at ho ht
      simpa only [emitQ, List.append_assoc, List.singleton_append] using
        ih (out ++ [b]) tape (by omega) (by omega)

private theorem scan (pre rest c tape : List Bool) (hx : x.length ≤ i)
    (he : x = pre ++ rest) (hc : c.length = m) (ho : (f x c).length ≤ o)
    (ht : rest.length + (f x c).length + 2 ≤ tape.length) :
    play (i := i) (m := m) (o := o) f tape
      (cfg x (some (readQ pre c)) pre.length [] (by rw [he]; simp)) =
      pure (cfg x none x.length (f x c) le_rfl) := by
  have hlen := congrArg List.length he
  simp only [List.length_append] at hlen
  induction rest generalizing pre tape with
  | nil =>
    simp only [List.append_nil] at he
    subst pre
    cases tape with
    | nil => simp at ht
    | cons bit tape =>
      rw [step]
      have hs := inputSymbol_eq_none_of_boundary
        (cfg := (cfg x (some (readQ (i := i) (m := m) (o := o) x c)) x.length [] le_rfl).tapes)
        (Or.inr (by simp [cfg]))
      rw [hs]
      simp only [readQ, transition, val_pack hx, val_pack hc.le, hc, lt_self_iff_false,
        ↓reduceIte, stay, Option.toList_none, List.append_nil]
      simp only [List.length_nil, List.length_cons] at ht
      simpa only [List.nil_append] using emit (i := i) (m := m) (x := x) f (f x c) [] tape ho (by omega)
  | cons b rest ih =>
    cases tape with
    | nil => simp at ht
    | cons bit tape =>
      simp only [List.length_cons] at hlen ht
      have hlt : pre.length < x.length := by omega
      have hpi : pre.length < i := by omega
      have hs := inputSymbolInner
        (cfg := (cfg x (some (readQ (i := i) (m := m) (o := o) pre c)) pre.length [] hlt.le).tapes)
        pre.length (by simp [cfg, Nat.add_comm]) hlt
      have hb : x[pre.length] = b := by subst x; simp
      rw [step, hs, hb]
      simp only [readQ, transition, val_pack hpi.le, val_pack hc.le, hc, lt_self_iff_false,
        ↓reduceIte, hpi]
      rw [advance _ _ hlt]
      simpa only [readQ, List.length_append, List.length_singleton] using
        ih (pre ++ [b]) tape (by simpa using he) (by omega) (by simp; omega)

private theorem collect (front rest padding : List Bool)
    (hc : (front ++ rest).length = m) :
    play (i := i) (m := m) (o := o) f (rest ++ padding)
      (cfg x (some (readQ [] front)) 0 [] (Nat.zero_le _)) =
    play (i := i) (m := m) (o := o) f padding
      (cfg x (some (readQ [] (front ++ rest))) 0 [] (Nat.zero_le _)) := by
  induction rest generalizing front with
  | nil => simp
  | cons b rest ih =>
    simp only [List.length_append, List.length_cons] at hc
    have hf : front.length < m := by omega
    rw [List.cons_append, step]
    simp only [readQ, transition, val_pack (show ([] : List Bool).length ≤ i by simp),
      val_pack hf.le, hf, ↓reduceIte, stay, Option.toList_none, List.append_nil]
    simpa only [readQ, List.append_assoc, List.singleton_append] using
      ih (front ++ [b]) (by simp; omega)

/-- The tape prefix is used in order. All extra coins, including arbitrary padding
after the halt, are irrelevant. This equality retains the actual halt flag. -/
theorem compile_fixed (inputBound coinCount outputBound : ℕ)
    (f : List Bool → List Bool → List Bool) (x c padding : List Bool)
    (hx : x.length ≤ inputBound) (hc : c.length = coinCount)
    (hout : (f x c).length ≤ outputBound)
    (hpad : x.length + (f x c).length + 2 ≤ padding.length) :
    replay (compile inputBound coinCount outputBound f) x (c ++ padding) =
      pure (true, f x c) := by
  have hinit : (table inputBound coinCount outputBound f).initialConfig x =
      cfg x (some (readQ [] [])) 0 [] (Nat.zero_le _) := by
    refine Config.ext ?_ (funext fun a => a.elim0)
    exact Cfg.ext_zero_tapes rfl rfl rfl
  have h := collect (i := inputBound) (m := coinCount) (o := outputBound)
    (x := x) f [] c padding (by simpa using hc)
  rw [List.nil_append] at h
  have hscan := scan f [] x c padding hx (by simp) hc hout hpad
  simp only [List.length_nil] at hscan
  rw [← hinit, hscan] at h
  unfold replay compile
  dsimp only
  unfold play at h
  rw [h, map_pure]
  rfl

/-- A zero-coin logical tape gives deterministic transitions even at unreachable states. -/
theorem compile_deterministic (inputBound outputBound : ℕ)
    (f : List Bool → List Bool → List Bool) :
    (compile inputBound 0 outputBound f).Deterministic := by
  intro q a w r
  simp only [compile, table]
  cases (code (i := inputBound) (m := 0) (o := outputBound)).symm q with
  | inl p => cases p; simp [transition]
  | inr y => rfl

theorem run_replay (A : Machine) (x : List Bool) :
    A.run x = (BitString.uniformList A.time).bind
      (fun tape => (ProbComp.eval (replay A x tape)).map Prod.snd) := by
  rw [Machine.run, MultiTapePTM.run, MultiTapePTM.runFrom, ProbComp.eval_map,
    ProbComp.eval, MultiTapePTM.interpret_runConfigFrom_eq_coins _ _ _ _
      (ProbComp.eval_uniform Bool), PMF.map_bind]
  simp only [replay, ProbComp.eval_map, PMF.map_comp]
  rfl

/-- The fair-coin output law uses exactly the logical tape length. Taking the prefix
of the physical tape removes all the unused coins via a measure-preserving projection. -/
theorem compile_run (inputBound coinCount outputBound : ℕ)
    (f : List Bool → List Bool → List Bool) (x : List Bool)
    (hx : x.length ≤ inputBound)
    (hout : ∀ c : List Bool, c.length = coinCount → (f x c).length ≤ outputBound) :
    (compile inputBound coinCount outputBound f).run x =
      (BitString.uniformList coinCount).map (f x) := by
  let A := compile inputBound coinCount outputBound f
  have ht : A.time = coinCount + inputBound + outputBound + 2 := rfl
  have hm : coinCount ≤ A.time := by omega
  rw [run_replay, ← BitString.uniformList_take hm, PMF.map_comp]
  apply PMF.bind_congr_on_support
  intro tape htape
  have hlen : tape.length = A.time := BitString.length_of_mem_support_uniformList htape
  have hc : (tape.take coinCount).length = coinCount := by simp [hlen, hm]
  have ho := hout _ hc
  have h := compile_fixed inputBound coinCount outputBound f x (tape.take coinCount)
    (tape.drop coinCount) hx hc ho (by rw [List.length_drop]; omega)
  rw [List.take_append_drop] at h
  rw [h, ProbComp.eval_pure, PMF.pure_map]
  rfl

#print axioms compile_fixed
#print axioms compile_deterministic
#print axioms run_replay
#print axioms compile_run

end
end AdvancedEncryption.ExpLUT.Practical.FiniteTM
