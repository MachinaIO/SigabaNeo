import SigabaNeoStd.Machines.ComponentMachine.Words.F1
import SigabaNeoStd.Machines.ComponentMachine.Words.Counters

/-!
# Generic blocks for fixed-tape programs

* `repS p n`: `n + 1` copies of `p` in sequence (an unrolled loop of constant length), with its
  action on an abstract state (`run_repS`), obliviousness and its charged time.
* `implements_progT`: `implements_prog` with the hypothesis that the exact time and the word
  lengths of the run depend only on the parameters, instead of `ObP`. `obP_seq_obl` provides it
  for a program `ObP` on the public tapes followed by an oblivious one, which may write the
  public tapes (typically the outputs over the parameter tapes).
* `loop_ge`: a loop costs at least `2 |s t| + 4` per round for a tape `t` it leaves alone.
* `bitsBE_bitsVal_le`: a short word as a padded word of `w` bits.
-/

namespace SigabaNeo.ComponentMachines.Shift

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.Words

variable {k : ℕ}

/-! ### Unrolled repetition -/

/-- `n + 1` copies of `p` in sequence. -/
def repS (p : Prog k) : ℕ → Prog k
  | 0 => p
  | n + 1 => .seq p (repS p n)

theorem run_repS {σ : Type} (p : Prog k) (G : σ → Store k) (f : σ → σ)
    (h : ∀ a, run p (G a) = G (f a)) : ∀ (n : ℕ) (a : σ), run (repS p n) (G a) = G (f^[n + 1] a)
  | 0, a => h a
  | n + 1, a => by
    rw [repS, run_seq, h, run_repS p G f h n, ← Function.iterate_succ_apply f (n + 1) a]

theorem obl_repS {p : Prog k} (hp : p.Obl) : ∀ n, (repS p n).Obl
  | 0 => hp
  | n + 1 => .seq hp (obl_repS hp n)

theorem cntU_repS (M : ℕ) (p : Prog k) : ∀ n, cntU M (repS p n) = (n + 1) * cntU M p
  | 0 => by simp [repS]
  | n + 1 => by rw [repS, cntU, cntU_repS M p n]; ring

/-! ### Implementations whose time depends only on the parameters -/

/-- An `ObP` program followed by an oblivious one: equal times and equal word lengths on agreeing
stores. The oblivious part may write the public tapes. -/
theorem obP_seq_obl {P : Finset (Fin k)} {p q : Prog k} (hp : ObP P p) (hq : q.Obl)
    {s s' : Store k} (h : Agree P s s') :
    exactTime (.seq p q) s = exactTime (.seq p q) s' ∧
      SameLens (run (.seq p q) s) (run (.seq p q) s') := by
  obtain ⟨e, a⟩ := hp.agree h
  obtain ⟨l, e2⟩ := hq.sameLens hq rfl a.1
  exact ⟨by rw [exactTime_seq, exactTime_seq, e, e2], l⟩

/-- **A program implementing a deterministic Component**, from equal times and word lengths on every
admissible input and the zero inputs. -/
theorem implements_progT (component : Circuit.Component) (p : Prog k) (hp : p.WF) (hc : p.CoinFree)
    (hrand : ∀ ps, component.randAt ps = 0) (hk : component.params.length + component.outputs.length ≤ k)
    (hT : ∀ ps xs, component.Admissible ps xs →
      exactTime p (component.inputStore k ps xs) = exactTime p (canon component k ps) ∧
        SameLens (run p (component.inputStore k ps xs)) (run p (canon component k ps)))
    (hrun : ∀ ps xs, component.Admissible ps xs →
      run p (component.inputStore k ps xs) = component.outputStore0 k ps (component.meaning ps xs [])) :
    (toComponent (progM (relay component p))).Implements component fun ps => exactTime (relay component p) (canon component k ps) := by
  refine implements_toComponent _ component _ fun ps xs hx =>
    ⟨PMF.pure (run (relay component p) (component.inputStore k ps xs)), ?_, ?_⟩
  · have hA := hT ps xs hx
    rw [← exactTime_relay_congr component p hA.1 hA.2]
    exact exact_progM _ (wf_relay component hp) (coinFree_relay component hc) _
  · rw [law_of_randAt_eq_zero component (hrand ps), PMF.pure_map, PMF.pure_map]
    congr 1
    funext i
    simp only [cut, Function.comp]
    split_ifs with hi
    · exact run_relay_agree component hk p hx.1 _ _ (hrun ps xs hx) i hi
    · rfl

/-! ### Lower bounds -/

/-- A loop costs at least `2 |s t| + 4` per round, for a tape `t` it leaves alone. -/
theorem loop_ge (i : Fin k) (b : Prog k) (t : Fin k) (hp : (Prog.loop i b).Preserves t)
    (hc : (Prog.loop i b).CoinFree) (s : Store k) :
    (s i).length * (2 * (s t).length + 4) ≤ exactTime (.loop i b) s :=
  (cnt_loop_ge _ i b s).trans (cnt_le_exactTime _ s (maxGe_of_preserves _ hc hp s))

/-! ### Words -/

theorem bitsVal_replicate_false_append (n : ℕ) (l : List Bool) :
    bitsVal (List.replicate n false ++ l) = bitsVal l := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, bitsVal_cons_false, ih]

/-- A word of at most `w` bits, as a word of `w` bits. -/
theorem bitsBE_bitsVal_le {l : List Bool} {w : ℕ} (hl : l.length ≤ w) :
    Circuit.Component.bitsBE w (bitsVal l) = List.replicate (w - l.length) false ++ l := by
  rw [← bitsVal_replicate_false_append (w - l.length) l]
  exact bitsBE_bitsVal (by simp; omega)

end SigabaNeo.ComponentMachines.Shift
