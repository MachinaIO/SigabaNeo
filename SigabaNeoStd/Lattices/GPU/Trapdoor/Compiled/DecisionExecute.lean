import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionDispatch
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionWorkspace

/-!
# The complete grid and the global output of the first decision

An earlier failure of the proposal sampler leaves every heap byte
unchanged. A live proposal always receives a status. Only a tie also
changes the workspace.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4400000

variable {base w : ℕ} {key draw work coins : Buffer} {heap : List Alloc} {f : Data}
variable {a : Request} {z : State Id}

theorem scratch_bytes (f : Data) (base : ℕ) (l : Loc) (e : f.scratch base l) : Stack.both l := by
  unfold Data.scratch at e
  split at e
  · exact e
  · exact .inl e

theorem execute (h : Prepared base w key draw work coins heap f a) (ok : a.status = 0)
    (hd : 0 ≤ (f.total base)) (hb : initialWord base (f.total base) < 2^256) :
    Completed (machine base w key draw work coins heap) (combined (f.updated base w a draw work))
      (f.output base w a draw work) := by
  refine runBlock h.toInput h.keyOk hd (scaled_lt hb) (dispatch h ok hb) ?_ ?_
  · rintro l (e|e)
    · exact (Stack.privateByte (scratch_bytes f base l e)).2
    · exact stable_ext _ (resultWrites_stable _ e)
  · rintro l ⟨i,hi⟩
    obtain ⟨k,hk,rfl⟩ := owns hi
    have lt : k < 128 := by omega
    simp [start,planeMem,Data.output,install,Stack.image,sharedLoc,lt]

theorem skipped (h : Prepared base w key draw work coins heap f a) (fail : a.status ≠ 0)
    (hd : 0 ≤ (f.total base)) (hb : scaled base (f.total base) < 2^352) :
    ∃ z, Result (machine base w key draw work coins heap) z ∧
      ∀ l, stable l → z.mem l = (machine base w key draw work coins heap).init l := by
  let P := machine base w key draw work coins heap
  let N := start base w key draw work coins heap f
  have done : Dispatch base w P work f blank N N := by
    intro s hs
    obtain ⟨z,r,hz⟩ := enter (N := N) h hs
    rw [ite_eq_right fail] at hz
    exact ⟨z,Block.Spec.inputs r stable_ext,hz.sub (Live.sub trivial)⟩
  obtain ⟨z,out⟩ := runBlock h.toInput h.keyOk hd hb done (fun _ u => u.elim) (fun _ _ => rfl)
  refine ⟨z,out.finished,fun l hl => out.preserved _ ?_⟩
  rintro ⟨_,⟨_,e⟩|e⟩
  · obtain ⟨_,_,rfl⟩ := owns e
    exact hl
  · exact e.elim

theorem reply (out : Output (machine base w key draw work coins heap)
    (combined (f.updated base w a draw work)) (f.output base w a draw work) z) (l : Loc)
    (e : resultWrites base w draw work (f.answer base a) l) :
    z.mem l = f.reply base w a draw work l :=
  (out.changed l ⟨threadZero,.inr (.inr e)⟩).trans
    (output_stable _ _ _ _ _ _ _ (resultWrites_stable _ e))

theorem untouched (out : Output (machine base w key draw work coins heap)
    (combined (f.updated base w a draw work)) (f.output base w a draw work) z)
    (l : Loc) (hl : stable l) (ne : ¬resultWrites base w draw work (f.answer base a) l) :
    z.mem l = (machine base w key draw work coins heap).init l := by
  apply out.preserved
  rintro ⟨_,⟨_,e⟩|e|e⟩
  · obtain ⟨_,_,rfl⟩ := owns e
    exact hl
  · exact (Stack.privateByte (scratch_bytes f base l e)).1 hl
  · exact ne e

theorem resume (h : Prepared base w key draw work coins heap f a)
    (out : Output (machine base w key draw work coins heap)
      (combined (f.updated base w a draw work)) (f.output base w a draw work) z)
    (tie : f.answer base a = none) :
    Workspace base w work z.mem (scaled base (f.total base)) (f.tail base a) a := by
  have eq := reply out
  unfold Data.reply at eq
  rw [tie] at eq
  exact Refill.Save.kept h.separate eq (fun _ hi => Refill.Save.keptCoin h.separate eq hi)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
