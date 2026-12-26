import SigabaNeoStd.Examples.Regev.Impl.Basic
import SigabaNeoStd.Examples.Regev.ReductionIR
import SigabaNeoStd.Machines.IRMachine.Branch

/-!
# `FillChunks` on column primitives

The output port of `FillChunks⟨c, w, L, W⟩` has width `0`, so its output word is empty: the
machine only has to leave the tapes after the parameter tapes blank. On six tapes (`0` `c`, `1`
`w`, `2` `L`, `3` `W`, `4` `y`, `5` `k`) it clears the input tapes `y` and `k` with two primitives
run on those tapes alone (`implements_extend`): it never touches the parameter tapes, so its time
`2 max(L, W) + 2 W + 6` does not depend on `c` or `w`.
-/

namespace SigabaNeo.Examples.Regev

open SigabaNeo.Graph SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.IRMachines

namespace FillChunksTM

/-- Clear both tapes. -/
def prog : Prog 2 := .seq (.prim (.clear 0)) (.prim (.clear 1))

/-- The input tapes `y` and `k`. -/
def e : Fin 2 ↪ Fin 6 := ⟨fun j => ⟨j.val + 4, by omega⟩, fun a b h => by
  simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩

@[simp] theorem e_val (j : Fin 2) : (e j).val = j.val + 4 := rfl

theorem wf : prog.WF := ⟨trivial, trivial⟩
theorem coinFree : prog.CoinFree := rfl
theorem obl : prog.Obl := .seq (.prim _) (.prim _)

/-- Width-`0` outputs: the output store is blank. -/
theorem outputStore_eq (ps : List ℕ) (ys : List (List ℕ)) (i : Fin 6) :
    FillChunks.outputStore 6 ps ys i = [] := by
  have h0 : ∀ e, Size.eval 0 e (0 : Size) = 0 := fun _ => rfl
  have hall : ∀ l ∈ List.map (fun _ => ([] : List Bool)) ps ++
      FillChunks.words ps FillChunks.outputs ys, l = [] := by
    intro l hl
    rcases List.mem_append.mp hl with hm | hm
    · simp at hm; exact hm.2
    · match ys with
      | [] => simp [IR.words, FillChunks, pt] at hm
      | y :: _ =>
        simp [IR.words, FillChunks, pt, h0] at hm
        rw [hm]; simp [IR.bitsBE]
  simp only [IR.outputStore, List.getD_eq_getElem?_getD]
  rcases h : (List.map (fun _ => ([] : List Bool)) ps ++
      FillChunks.words ps FillChunks.outputs ys)[i.val]? with _ | l
  · rfl
  · exact hall l (List.mem_of_getElem? h)

theorem implements :
    (toIR (Turing.MultiTapePTM.ofDeterministic ((Exact.detOf (compile prog)).extendTapes e) :
      PM 6 prog.State)).Implements FillChunks
      (fun ps => exactTime prog (fun j => canon FillChunks 6 ps (e j))) :=
  implements_extend FillChunks e prog wf coinFree obl (fun _ => rfl) fun ps xs hx i hi => by
    rw [outputStore_eq]
    have hl : ps.length = 4 := hx.1
    have : i ∈ Set.range e := ⟨⟨i.val - 4, by omega⟩, Fin.ext (by simp; omega)⟩
    obtain ⟨j, rfl⟩ := this
    rw [place_apply_embed]
    fin_cases j <;> simp [prog, run_prim, Prim.apply]

/-! ### Running time -/

theorem canon_e (c w L W : ℕ) :
    (fun j => canon FillChunks 6 [c, w, L, W] (e j)) =
      ofList [(List.replicate L 0).flatMap (IR.bitsBE 1), IR.bitsBE W 0] := by
  funext j
  fin_cases j <;> simp [canon, IR.inputStore, IR.words, IR.zeroInputs, FillChunks, pt, IR.env,
    Size.eval, List.lookup]

theorem steps_eq (c w L W : ℕ) :
    exactTime prog (fun j => canon FillChunks 6 [c, w, L, W] (e j)) = 2 * max L W + 2 * W + 6 := by
  rw [canon_e]
  set s : Tape.Store 2 := ofList [(List.replicate L 0).flatMap (IR.bitsBE 1), IR.bitsBE W 0]
  have h0 : (s 0).length = L := by simp [s]
  have h1 : (s 1).length = W := by simp [s]
  have hm : maxLen s = max L W := by
    refine le_antisymm ((maxLen_le_iff _ _).mpr fun i => ?_) ?_
    · fin_cases i
      · simp only [Fin.zero_eta, h0]; omega
      · simp only [Fin.mk_one, h1]; omega
    · have := length_le_maxLen s 0; have := length_le_maxLen s 1; omega
  have hm' : maxLen (Function.update s 0 []) = W := by
    refine le_antisymm ((maxLen_le_iff _ _).mpr fun i => ?_) ?_
    · fin_cases i
      · simp
      · simp [h1]
    · have := length_le_maxLen (Function.update s 0 []) 1
      simpa [Function.update_apply, h1] using this
  simp only [prog, exactTime, run_prim, Prim.apply, Prim.pad, hm, hm']
  omega

end FillChunksTM

/-- **`FillChunks` on column primitives**: the output word is empty, so the machine clears the
input tapes `y` and `k`, which alone it sees; `Θ(L + W)` steps. -/
def FillChunks.tm : Impl FillChunks where
  label := "tm"
  cost := .add "L" "W"
  steps ps := exactTime FillChunksTM.prog (fun j => canon FillChunks 6 ps (FillChunksTM.e j))
  size := 6 * FillChunksTM.prog.size * 3 ^ 6 * IRMachine.entryBits 6 FillChunksTM.prog.size
  machine := ⟨_, FillChunksTM.implements, by rw [descLen_toIR, card_state]⟩
  tight := ⟨10, by norm_num, fun ps hps => by
    match ps, hps with
    | [c, w, L, W], _ =>
      have e3 : FillChunks.env [c, w, L, W] "L" = L := rfl
      have e4 : FillChunks.env [c, w, L, W] "W" = W := rfl
      simp only [Size.eval, e3, e4, FillChunksTM.steps_eq]
      constructor <;> omega⟩

end SigabaNeo.Examples.Regev
