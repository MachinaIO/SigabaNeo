import SigabaNeoStd.Examples.Regev.Impl.Basic
import SigabaNeoStd.Examples.Regev.ReductionIR
import SigabaNeoStd.Machines.IRMachine.Branch

/-!
# `LenRegion` on column primitives

The output port of `LenRegion⟨c, w, W⟩` has width `0`, so its output word is empty: the machine
only has to leave the tapes after the parameter tapes blank. On four tapes (`0` `c`, `1` `w`, `2`
`W`, `3` `k`) it clears the tape `k` with one primitive run on that tape alone
(`implements_extend`): it never touches the parameter tapes, so its time `2 W + 3` does not
depend on `c` or `w`.
-/

namespace SigabaNeo.Examples.Regev

open SigabaNeo.Graph SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.IRMachines

namespace LenRegionTM

/-- Clear the one tape. -/
def prog : Prog 1 := .prim (.clear 0)

/-- The tape `k`. -/
def e : Fin 1 ↪ Fin 4 := ⟨fun _ => 3, fun _ _ _ => Subsingleton.elim _ _⟩

theorem wf : prog.WF := trivial
theorem coinFree : prog.CoinFree := rfl
theorem obl : prog.Obl := .prim _

@[simp] theorem e_apply (j : Fin 1) : e j = 3 := rfl

/-- Width-`0` outputs: the output store is blank. -/
theorem outputStore_eq (ps : List ℕ) (ys : List (List ℕ)) (i : Fin 4) :
    LenRegion.outputStore 4 ps ys i = [] := by
  have h0 : ∀ e, Size.eval 0 e (0 : Size) = 0 := fun _ => rfl
  have hall : ∀ l ∈ List.map (fun _ => ([] : List Bool)) ps ++
      LenRegion.words ps LenRegion.outputs ys, l = [] := by
    intro l hl
    rcases List.mem_append.mp hl with hm | hm
    · simp at hm; exact hm.2
    · match ys with
      | [] => simp [IR.words, LenRegion, pt] at hm
      | y :: _ =>
        simp [IR.words, LenRegion, pt, h0] at hm
        rw [hm]; simp [IR.bitsBE]
  simp only [IR.outputStore, List.getD_eq_getElem?_getD]
  rcases h : (List.map (fun _ => ([] : List Bool)) ps ++
      LenRegion.words ps LenRegion.outputs ys)[i.val]? with _ | l
  · rfl
  · exact hall l (List.mem_of_getElem? h)

theorem implements :
    (toIR (Turing.MultiTapePTM.ofDeterministic ((Exact.detOf (compile prog)).extendTapes e) :
      PM 4 prog.State)).Implements LenRegion
      (fun ps => exactTime prog (fun j => canon LenRegion 4 ps (e j))) :=
  implements_extend LenRegion e prog wf coinFree obl (fun _ => rfl) fun ps xs hx i hi => by
    rw [outputStore_eq]
    have hl : ps.length = 3 := hx.1
    have : i ∈ Set.range e := ⟨0, Fin.ext (by have := i.isLt; simp; omega)⟩
    obtain ⟨j, rfl⟩ := this
    rw [place_apply_embed]
    simp [prog, run_prim, Prim.apply, Subsingleton.elim j 0]

/-! ### Running time -/

theorem canon_e (c w W : ℕ) (j : Fin 1) : canon LenRegion 4 [c, w, W] (e j) = IR.bitsBE W 0 := by
  simp [canon, IR.inputStore, IR.words, IR.zeroInputs, LenRegion, pt, IR.env, Size.eval,
    List.lookup]

theorem steps_eq (c w W : ℕ) :
    exactTime prog (fun j => canon LenRegion 4 [c, w, W] (e j)) = 2 * W + 3 := by
  simp only [canon_e]
  have : maxLen (fun _ : Fin 1 => IR.bitsBE W 0) = W := by
    refine le_antisymm ((maxLen_le_iff _ _).mpr fun _ => by simp) ?_
    have := length_le_maxLen (fun _ : Fin 1 => IR.bitsBE W 0) 0
    simpa using this
  simp [prog, exactTime, this, Prim.pad]

end LenRegionTM

/-- **`LenRegion` on column primitives**: the output word is empty, so the machine clears the
input tape `k`, which alone it sees; `2 W + 3` steps. -/
def LenRegion.tm : Impl LenRegion where
  label := "tm"
  cost := "W"
  steps ps := exactTime LenRegionTM.prog (fun j => canon LenRegion 4 ps (LenRegionTM.e j))
  size := 6 * LenRegionTM.prog.size * 3 ^ 4 * IRMachine.entryBits 4 LenRegionTM.prog.size
  machine := ⟨_, LenRegionTM.implements, by rw [descLen_toIR, card_state]⟩
  tight := ⟨5, by norm_num, fun ps hps => by
    match ps, hps with
    | [c, w, W], _ =>
      have e3 : LenRegion.env [c, w, W] "W" = W := rfl
      simp only [Size.eval, e3, LenRegionTM.steps_eq]
      constructor <;> omega⟩

end SigabaNeo.Examples.Regev
