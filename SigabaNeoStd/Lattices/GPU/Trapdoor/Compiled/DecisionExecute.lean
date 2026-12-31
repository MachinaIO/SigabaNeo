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
set_option maxHeartbeats 1800000

variable {key draw work coins : Buffer} {heap : List Alloc} {f : Data}
variable {a : Request} {z : State Id}

theorem scratch_bytes (f : Data) (l : Loc) (e : f.scratch l) : Stack.both l := by
  unfold Data.scratch at e
  split at e
  · exact e
  · exact .inl e

theorem execute (h : Prepared key draw work coins heap f a) (ok : a.status = 0)
    (hd : 0 ≤ f.total) (hb : f.total < 2^112) :
    Completed (machine key draw work coins heap) (combined (f.updated a draw work))
      (f.output a draw work) := by
  refine runBlock h.toInput h.keyOk hd (by omega) (dispatch h ok hd hb) ?_ ?_
  · rintro l (e|e)
    · exact (Stack.privateByte (scratch_bytes f l e)).2
    · exact stable_ext _ (resultWrites_stable _ e)
  · rintro l ⟨i,hi⟩
    obtain ⟨k,hk,rfl⟩ := owns hi
    have lt : k < 128 := by omega
    simp [Data.output,install,Stack.image,sharedLoc,lt]

theorem skipped (h : Prepared key draw work coins heap f a) (fail : a.status ≠ 0)
    (hd : 0 ≤ f.total) (hb : f.total < 2^127) :
    ∃ z, Result (machine key draw work coins heap) z ∧
      ∀ l, stable l → z.mem l = (machine key draw work coins heap).init l := by
  let P := machine key draw work coins heap
  let N := start key draw work coins heap f
  have done : Dispatch P key draw f blank N N := by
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

theorem reply (out : Output (machine key draw work coins heap)
    (combined (f.updated a draw work)) (f.output a draw work) z) (l : Loc)
    (e : resultWrites draw work (f.answer a) l) :
    z.mem l = f.reply a draw work l :=
  (out.changed l ⟨threadZero,.inr (.inr e)⟩).trans
    (output_stable _ _ _ _ _ (resultWrites_stable _ e))

theorem untouched (out : Output (machine key draw work coins heap)
    (combined (f.updated a draw work)) (f.output a draw work) z)
    (l : Loc) (hl : stable l) (ne : ¬resultWrites draw work (f.answer a) l) :
    z.mem l = (machine key draw work coins heap).init l := by
  apply out.preserved
  rintro ⟨_,⟨_,e⟩|e|e⟩
  · obtain ⟨_,_,rfl⟩ := owns e
    exact hl
  · exact (Stack.privateByte (scratch_bytes f l e)).1 hl
  · exact ne e

theorem limb_val {v : ℤ} (h : 0 ≤ v) (i : ℕ) :
    (limb v i).toNat % 2^32 = Fixed.word (v.toNat * 2^208) i := by
  have a : limb v i = u (Fixed.word (v.toNat*2^208) i) := by
    unfold limb Fixed.word
    apply congrArg u
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),Int.natCast_mod,
      Int.natCast_div,Int.natCast_mul,Int.toNat_of_nonneg h,Int.natCast_pow,
      Int.natCast_pow,Int.natCast_pow]
    rfl
  rw [a,word_small]

theorem resume (h : Prepared key draw work coins heap f a) (hd : 0 ≤ f.total)
    (out : Output (machine key draw work coins heap)
      (combined (f.updated a draw work)) (f.output a draw work) z)
    (tie : f.answer a = none) : Workspace 2 31 work z.mem (f.total.toNat*2^208) (f.tail a) a := by
  have eq := reply out
  unfold Data.reply at eq
  rw [tie] at eq
  have same := resultSaved h.separate eq
  refine ⟨fun _ hi => Save.readCoin same hi,?_,fun _ hi => Save.readBound same hi⟩
  intro i hi
  rw [← limb_val hd]
  match i with
  | 0 => exact Save.readFirst same
  | 1 => exact Save.readSecond same
  | i+2 =>
    by_cases k : i < 8
    · rw [pick hd,word_small,show WorkLayout.sumIndex 2 31+(i+2) = WorkLayout.sumIndex 2 31+2+i by omega]
      exact Save.readSum same k
    · obtain rfl : i = 8 := by omega
      exact Save.readLast same

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
