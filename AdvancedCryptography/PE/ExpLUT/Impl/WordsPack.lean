import PE.ExpLUT.RunStepShape
import SigabaNeoStd.Graph.Ops.Basic
import SigabaNeoStd.Machines.IRMachine.Branch

/-!
# `Pack` on column primitives

The output word of `Pack⟨n, w⟩` is its input word: `n w` bits read as `n` words of `w` bits, and
the output sits on the tape after the parameter tapes, where the input is. The machine runs one
primitive that leaves its tape alone (`copy 0 0`) on that tape only (`implements_extend`): it
never touches the parameter tapes, so its time `2 n w + 3` does not depend on their lengths.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Graph SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.IRMachines

namespace PackTM

/-- Leave the one tape alone. -/
def prog : Prog 1 := .prim (.copy 0 0)

/-- The tape `x`. -/
def e : Fin 1 ↪ Fin 3 := ⟨fun _ => 2, fun _ _ _ => Subsingleton.elim _ _⟩

theorem wf : prog.WF := trivial
theorem coinFree : prog.CoinFree := rfl
theorem obl : prog.Obl := .prim _

@[simp] theorem e_apply (j : Fin 1) : e j = 2 := rfl

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : Pack.Admissible ps xs) :
    ∃ n w x, ps = [n, w] ∧ xs = [x] ∧ x.length = n * w ∧ ∀ y ∈ x, y < 2 := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [n, w], [x], _, _ =>
    simp only [Pack, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq] at hsh
    refine ⟨n, w, x, rfl, rfl, ?_, ?_⟩
    · simpa [IR.env, Size.eval, List.lookup] using hsh.1
    · simpa [Size.eval] using hsh.2

theorem implements :
    (toIR (Turing.MultiTapePTM.ofDeterministic ((Exact.detOf (compile prog)).extendTapes e) :
      PM 3 prog.State)).Implements Pack
      (fun ps => exactTime prog (fun j => canon Pack 3 ps (e j))) :=
  implements_extend Pack e prog wf coinFree obl (fun _ => rfl) fun ps xs hx i hi => by
    obtain ⟨n, w, x, rfl, rfl, hl, hxb⟩ := admissible hx
    have hi2 : i = e 0 := Fin.ext (by have := i.isLt; simp at hi ⊢; omega)
    subst hi2
    rw [place_apply_embed]
    have e1 : Pack.meaning [n, w] [x] [] = [chunks n w (natsToBits x)] := rfl
    simp only [prog, run_prim, Prim.apply, Function.update_self, e1]
    simp only [IR.outputStore, IR.inputStore, IR.words, Pack, pt, e_apply, List.map_cons,
      List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append,
      Size.eval, IR.env, List.lookup, Fin.isValue, Option.getD_some, beq_self_eq_true, show ("w" == "n") = false from rfl]
    rw [Ops.flatMap_bitsBE_one hxb, ← unchunk, Ops.unchunk_chunks_of_length (by rw [Ops.length_natsToBits, hl])]
    rfl

/-! ### Running time -/

theorem steps_eq (n w : ℕ) :
    exactTime prog (fun j => canon Pack 3 [n, w] (e j)) = 2 * (n * w) + 3 := by
  have hc : ∀ j, canon Pack 3 [n, w] (e j) = (List.replicate (n * w) 0).flatMap (IR.bitsBE 1) := by
    intro j
    simp [canon, IR.inputStore, IR.words, IR.zeroInputs, Pack, pt, IR.env, Size.eval, List.lookup]
  have hl : ((List.replicate (n * w) 0).flatMap (IR.bitsBE 1)).length = n * w := by
    simp [List.length_flatMap, IR.length_bitsBE, List.sum_replicate]
  have : maxLen (fun j => canon Pack 3 [n, w] (e j)) = n * w := by
    refine le_antisymm ((maxLen_le_iff _ _).mpr fun j => by rw [hc, hl]) ?_
    have := length_le_maxLen (fun j => canon Pack 3 [n, w] (e j)) 0
    rwa [hc, hl] at this
  simp only [prog, exactTime, this, Prim.pad, Nat.add_zero]

end PackTM

/-- **`Pack` on column primitives**: the output word is the input word, on the tape after the
parameter tapes; one primitive on that tape alone, `2 n w + 3` steps. -/
def Pack.tm : Impl Pack where
  label := "tm"
  cost := .mul "n" "w"
  steps ps := exactTime PackTM.prog (fun j => canon Pack 3 ps (PackTM.e j))
  size := 6 * PackTM.prog.size * 3 ^ 3 * IRMachine.entryBits 3 PackTM.prog.size
  shaped := Pack.shaped
  machine := ⟨_, PackTM.implements, by decide, by rw [descLen_toIR, card_state]⟩
  tight := ⟨5, by norm_num, fun ps hps => by
    match ps, hps with
    | [n, w], _ =>
      have e1 : Pack.env [n, w] "n" = n := rfl
      have e2 : Pack.env [n, w] "w" = w := rfl
      simp only [Size.eval, e1, e2, PackTM.steps_eq]
      constructor <;> omega⟩

end AdvancedCryptography.ExpLUT.Arch
