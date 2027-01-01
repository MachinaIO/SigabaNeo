import SigabaNeoStd.Machines.ComponentMachine.RingParser.Pass2Prog

/-!
# The check pass: the length of the words

`maxLe_pass2`: every intermediate store of `pass2` has words of at most `maxLen s + 16` bits.
Only `templates` lengthens words (by at most `16` bits, on its own tapes); `main` is `F1`.
-/

namespace SigabaNeo.ComponentMachines.RingParser

namespace Pass2

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.Words
open scoped Prog

theorem maxLe_repP_snoc {M : ℕ} (d : Fin 35) :
    ∀ (n : ℕ) (s : Store 35), maxLen s ≤ M → (s d).length + n ≤ M →
      MaxLe M (repP (.prim (.snoc d true)) n) s
  | 0, s, hs, _ => hs
  | n + 1, s, hs, hd => by
    refine ⟨hs, maxLe_repP_snoc d n _ ?_ ?_⟩
    · exact maxLen_update_le _ _ _ hs (by simp; omega)
    · simp [run_prim, Prim.apply]; omega

theorem maxLe_templates {M : ℕ} (s : Store 35) (hM : maxLen s + 16 ≤ M) :
    MaxLe M templates s ∧ maxLen (run templates s) ≤ M := by
  have hl : ∀ t : Fin 35, (s t).length + 16 ≤ M := fun t => by
    have := length_le_maxLen s t; omega
  simp (config := {decide := true}) only [templates, fillT, MaxLe, run_seq, run_repP_snoc,
    run_prim, Prim.apply, Function.update_apply, ↓reduceIte]
  have h13 := hl 13; have h14 := hl 14; have h15 := hl 15; have h16 := hl 16
  have h17 := hl 17; have h18 := hl 18
  have hs : maxLen s ≤ M := by omega
  refine ⟨⟨maxLe_repP_snoc _ _ _ ?_ ?_, maxLe_repP_snoc _ _ _ ?_ ?_, maxLe_repP_snoc _ _ _ ?_ ?_,
    maxLe_repP_snoc _ _ _ ?_ ?_, ?_, ?_⟩, ?_⟩
  all_goals repeat (apply maxLen_update_le)
  all_goals first
    | exact hs
    | omega
    | (simp (config := {decide := true}) only [List.length_append, List.length_replicate,
        List.length_cons, Function.update_apply, ↓reduceIte]; omega)

/-- **The words of the pass** stay at most `M` long. -/
theorem maxLe_pass2' {M : ℕ} (s : Store 35) (hM : maxLen s + 16 ≤ M) : MaxLe M pass2 s := by
  obtain ⟨h1, h2⟩ := maxLe_templates s hM
  exact ⟨h1, maxLe_of_f1 (by omega) main f1_main _ h2⟩

end Pass2

end SigabaNeo.ComponentMachines.RingParser
