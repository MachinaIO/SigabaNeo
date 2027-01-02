import SigabaNeoStd.Circuit.Ops.Shapes
import SigabaNeoStd.Circuit.Ops.Basic
import SigabaNeoStd.Machines.ComponentMachine.Branch

/-!
# `Unpack` on column primitives

The output word of `Unpack⟨n, w⟩` is its input word: `n` words of `w` bits read as `n w` bits, on
the tape after the parameter tapes, where the input is. The machine runs one primitive that leaves
its tape alone on that tape only (`implements_extend`), in `2 n w + 3` steps, whatever the
parameter tapes hold.
-/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

namespace UnpackPayloadTM

/-- Leave the one tape alone. -/
def prog : Prog 1 := .prim (.copy 0 0)

/-- The tape `y`. -/
def e : Fin 1 ↪ Fin 3 := ⟨fun _ => 2, fun _ _ _ => Subsingleton.elim _ _⟩

theorem wf : prog.WF := trivial
theorem coinFree : prog.CoinFree := rfl
theorem obl : prog.Obl := .prim _

@[simp] theorem e_apply (j : Fin 1) : e j = 2 := rfl

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : Unpack.Admissible ps xs) :
    ∃ n w y, ps = [n, w] ∧ xs = [y] ∧ y.length = n := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [n, w], [y], _, _ =>
    simp only [Unpack, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq] at hsh
    exact ⟨n, w, y, rfl, rfl, by simpa [Component.env, Size.eval, List.lookup] using hsh.1⟩

theorem implements :
    (toComponent (Turing.MultiTapePTM.ofDeterministic ((Exact.detOf (compile prog)).extendTapes e) :
      PM 3 prog.State)).Implements Unpack
      (fun ps => exactTime prog (fun j => canon Unpack 3 ps (e j))) :=
  implements_extend Unpack e prog wf coinFree obl (fun _ => rfl) fun ps xs hx i hi => by
    obtain ⟨n, w, y, rfl, rfl, hl⟩ := admissible hx
    have hi2 : i = e 0 := Fin.ext (by have := i.isLt; simp at hi ⊢; omega)
    subst hi2
    rw [place_apply_embed]
    have e1 : Unpack.meaning [n, w] [y] [] = [fit (n * w) (bitsToNats (unchunk w y))] := rfl
    simp only [prog, run_prim, Prim.apply, Function.update_self, e1]
    simp only [Component.outputStore, Component.inputStore, Component.words, Unpack, pt, e_apply, List.map_cons,
      List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append,
      Size.eval, Component.env, List.lookup, Fin.isValue, Option.getD_some, beq_self_eq_true,
      show ("w" == "n") = false from rfl]
    rw [Ops.fit_of_length (by simp [bitsToNats, Ops.length_unchunk, hl]), Ops.flatMap_bitsToNats]
    rfl

/-! ### Running time -/

theorem steps_eq (n w : ℕ) :
    exactTime prog (fun j => canon Unpack 3 [n, w] (e j)) = 2 * (n * w) + 3 := by
  have hc : ∀ j, canon Unpack 3 [n, w] (e j) = (List.replicate n 0).flatMap (Component.bitsBE w) := by
    intro j
    simp [canon, Component.inputStore, Component.words, Component.zeroInputs, Unpack, pt, Component.env, Size.eval,
      List.lookup]
  have hl : ((List.replicate n 0).flatMap (Component.bitsBE w)).length = n * w := by
    simp [List.length_flatMap, Component.length_bitsBE, List.sum_replicate]
  have : maxLen (fun j => canon Unpack 3 [n, w] (e j)) = n * w := by
    refine le_antisymm ((maxLen_le_iff _ _).mpr fun j => by rw [hc, hl]) ?_
    have := length_le_maxLen (fun j => canon Unpack 3 [n, w] (e j)) 0
    rwa [hc, hl] at this
  simp only [prog, exactTime, this, Prim.pad, Nat.add_zero]

end UnpackPayloadTM

/-- **`Unpack` on column primitives**: the output word is the input word, on the tape after the
parameter tapes; one primitive on that tape alone, `2 n w + 3` steps. -/
def Unpack.payloadTM : Impl Unpack where
  label := "tm"
  cost := .mul "n" "w"
  steps ps := exactTime UnpackPayloadTM.prog (fun j => canon Unpack 3 ps (UnpackPayloadTM.e j))
  size := 6 * UnpackPayloadTM.prog.size * 3 ^ 3 * ComponentMachine.entryBits 3 UnpackPayloadTM.prog.size
  shaped := Unpack.shaped
  machine := ⟨_, UnpackPayloadTM.implements, by decide, by rw [descLen_toComponent, card_state]⟩
  tight := ⟨5, by norm_num, fun ps hps => by
    match ps, hps with
    | [n, w], _ =>
      have e1 : Unpack.env [n, w] "n" = n := rfl
      have e2 : Unpack.env [n, w] "w" = w := rfl
      simp only [Size.eval, e1, e2, UnpackPayloadTM.steps_eq]
      constructor <;> omega⟩

end SigabaNeo.Circuit.Ops
