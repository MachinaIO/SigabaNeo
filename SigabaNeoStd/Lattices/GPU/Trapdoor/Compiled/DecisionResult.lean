import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionStatus
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionSave
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFPModel

/-!
# Instructions 964 to 1002 of decision_first_kernel

The leader arrives with the filter outcome in register 769. It stores the
matching `Proposal::status` and, only when the filter is undecided, saves the
request for the second decision in the workspace. Both paths stop in front of
the exit at instruction 1003.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4400000

variable {base w : ℕ} {key draw work coins : Buffer} {heap : List Alloc} {f : Data}
variable {a : Request} {s : Thread} {x y i : ℕ} {acc : ℕ} {result : Option Bool}
variable {M : Mem} {l : Loc}

abbrev resultWrites (base w : ℕ) (draw work : Buffer) :=
  Refill.Save.writes base w draw work 0

theorem inputs_stable (l : Loc) (k : Save.inputs coins l) : stable l := by
  rcases k with k|⟨_,_,k⟩
  · exact args_stable l k
  · exact stable_field l k

theorem resultWrites_stable (l : Loc) (k : resultWrites base w draw work result l) : stable l := by
  rcases k with k|⟨_,k⟩
  · exact stable_field l k
  · obtain ⟨_,rfl⟩ := Refill.Save.saveWrites_heap k
    trivial

theorem status_inputs (hd : coins.slot ≠ draw.slot) (l : Loc)
    (k : draw.field 4 (WorkLayout.drawStatus w) l) : ¬Save.inputs coins l := by
  rintro (r|⟨_,_,_,_,r⟩)
  · exact status_args l k r
  · obtain ⟨_,_,rfl⟩ := k
    exact hd (Loc.heap.inj r).1.symm

/-- Instructions 964 to 1002. The leader stores the status of the filter outcome,
saves the request when the outcome is undecided and reaches the exit. -/
theorem resultRun (h : Prepared base w key draw work coins heap f a)
    (hs : Abs s 964 ((769,u (FP.code result))::added x y acc 1572864 1572896)) :
    ∃ z, Lane (machine base w key draw work coins heap) threadZero stable
        (start base w key draw work coins heap f) (Refill.Save.totalMem base w draw work a acc y result) s z
        (resultWrites base w draw work result) ∧
      Abs z 1003 [] := by
  obtain ⟨b,wr,hb⟩ := statusRun h (code_le result) hs (paramAt h (i := 1) (by decide))
  have first : Lane (machine base w key draw work coins heap) threadZero stable
      (start base w key draw work coins heap f) (Refill.Save.totalMem base w draw work a acc y result) s b
      (draw.field 4 (WorkLayout.drawStatus w)) :=
    Block.Spec.inputs (recast wr fun _ k => (Refill.Save.resultMem_status k).symm) args_stable
  by_cases tie : result = none
  · subst tie
    replace hb : Abs b 974 (added x y acc 1572864 1572896) := hb
    obtain ⟨z,sv,hz⟩ := Save.saveRun h (paramAt h (i := 3) (by decide))
      (paramAt h (i := 2) (by decide)) hb
    have all := first.follow (recast sv fun _ k => (Refill.Save.resultMem_save h.separate (Refill.Save.saveWrites_all k)).symm)
      inputs_stable (status_inputs h.distinctStatus)
    have same : resultWrites base w draw work none =
        fun l => draw.field 4 (WorkLayout.drawStatus w) l ∨ Refill.Save.saveWrites base w work 0 l :=
      funext fun _ => propext ⟨fun k => k.imp id And.right,fun k => k.imp id fun w => ⟨rfl,w⟩⟩
    rw [same]
    exact ⟨z,all,hz⟩
  · have same : resultWrites base w draw work result = draw.field 4 (WorkLayout.drawStatus w) :=
      funext fun _ => propext ⟨fun k => k.elim id fun w => (tie w.1).elim,.inl⟩
    have ne : FP.code result ≠ 2 := by
      rcases result with _|_|_ <;> first | exact (tie rfl).elim | decide
    rw [ite_eq_right ne] at hb
    rw [same]
    exact ⟨b,first,hb.sub fun _ _ k => nomatch k⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
