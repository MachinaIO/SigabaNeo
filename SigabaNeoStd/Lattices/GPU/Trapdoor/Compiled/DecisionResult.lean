import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionStatus
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionSave
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFPModel

/-!
# Instructions 661 to 699 of decision_first_kernel

The leader arrives with the filter outcome in register 495. It stores the
matching `Proposal::status` and, only when the filter is undecided, saves the
request for the second decision in the workspace. Both paths stop in front of
the exit at instruction 700.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {key draw work coins : Buffer} {heap : List Alloc} {f : Data}
variable {a : Request} {s : Thread} {x y i : ℕ} {p q e : UInt64} {result : Option Bool}
variable {M : Mem} {l : Loc}

/-- The bytes written for a filter outcome: the proposal status and, on an
undecided outcome, the saved request. -/
def resultWrites (draw work : Buffer) (result : Option Bool) : WriteSet := fun l =>
  draw.field 4 drawStatus l ∨ (result = none ∧ Save.writes work l)

/-- The status image on the allocation of the proposal and the saved request
elsewhere. Only the bytes in `resultWrites` are observable. -/
def resultMem (draw work : Buffer) (a : Request) (x y : ℕ) (p q e : UInt64)
    (result : Option Bool) : Mem
  | l@(.heap k _) =>
    if k = draw.slot then draw.image 4 (fun _ => statusOf (FP.code result)) l
    else Save.final work a x y p q e l
  | _ => .leftover

theorem code_le (result : Option Bool) : FP.code result ≤ 2 := by
  rcases result with _|_|_ <;> decide

theorem status_lt (result : Option Bool) : statusOf (FP.code result) < 2^(8*4) := by
  rcases result with _|_|_ <;> decide

theorem resultMem_status (k : draw.field 4 drawStatus l) :
    resultMem draw work a x y p q e result l =
      draw.image 4 (fun _ => statusOf (FP.code result)) l := by
  obtain ⟨_,_,rfl⟩ := k
  exact ite_eq_left rfl

theorem resultMem_save (hd : draw.slot ≠ work.slot) (k : Save.writes work l) :
    resultMem draw work a x y p q e result l = Save.final work a x y p q e l := by
  obtain ⟨_,rfl⟩ := Save.writes_heap k
  exact ite_eq_right hd.symm

theorem inputs_stable (l : Loc) (k : Save.inputs coins l) : stable l := by
  rcases k with k|⟨_,_,k⟩
  · exact args_stable l k
  · exact stable_field l k

theorem resultWrites_stable (l : Loc) (k : resultWrites draw work result l) : stable l := by
  rcases k with k|⟨_,k⟩
  · exact stable_field l k
  · obtain ⟨_,rfl⟩ := Save.writes_heap k
    trivial

theorem status_inputs (hd : coins.slot ≠ draw.slot) (l : Loc)
    (k : draw.field 4 drawStatus l) : ¬Save.inputs coins l := by
  rintro (r|⟨_,_,_,_,r⟩)
  · exact status_args l k r
  · obtain ⟨_,_,rfl⟩ := k
    exact hd (Loc.heap.inj r).1.symm

/-- A lane may report any final memory that agrees on its write set. -/
theorem recast {T : Type} {P : Machine T} {t : T} {R W : Loc → Prop} {A N N' : Mem}
    {s z : Thread} (h : Lane P t R A N s z W) (same : ∀ l, W l → N l = N' l) :
    Lane P t R A N' s z W :=
  Block.Spec.change h (.refl _) ⟨fun _ _ => rfl,same⟩

/-- Instructions 661 to 699. The leader stores the status of the filter outcome,
saves the request when the outcome is undecided and reaches the exit. -/
theorem resultRun (h : Prepared key draw work coins heap f a)
    (hs : Abs s 661 ((495,u (FP.code result))::added x y p q e 1572864 1572896)) :
    ∃ z, Lane (machine key draw work coins heap) threadZero stable
        (start key draw work coins heap f) (resultMem draw work a x y p q e result) s z
        (resultWrites draw work result) ∧
      Abs z 700 [] := by
  obtain ⟨b,wr,hb⟩ := statusRun h (code_le result) hs (paramAt h (i := 1) (by decide))
  have first : Lane (machine key draw work coins heap) threadZero stable
      (start key draw work coins heap f) (resultMem draw work a x y p q e result) s b
      (draw.field 4 drawStatus) :=
    Block.Spec.inputs (recast wr fun _ k => (resultMem_status k).symm) args_stable
  by_cases tie : result = none
  · subst tie
    replace hb : Abs b 671 (added x y p q e 1572864 1572896) := hb
    obtain ⟨z,sv,hz⟩ := Save.saveRun h (paramAt h (i := 3) (by decide))
      (paramAt h (i := 2) (by decide)) hb
    have all := first.follow (recast sv fun _ k => (resultMem_save h.separate k).symm)
      inputs_stable (status_inputs h.distinctStatus)
    have same : resultWrites draw work none =
        fun l => draw.field 4 drawStatus l ∨ Save.writes work l :=
      funext fun _ => propext ⟨fun k => k.imp id And.right,fun k => k.imp id fun w => ⟨rfl,w⟩⟩
    rw [same]
    exact ⟨z,all,hz⟩
  · have same : resultWrites draw work result = draw.field 4 drawStatus :=
      funext fun _ => propext ⟨fun k => k.elim id fun w => (tie w.1).elim,.inl⟩
    have ne : FP.code result ≠ 2 := by
      rcases result with _|_|_ <;> first | exact (tie rfl).elim | decide
    rw [ite_eq_right ne] at hb
    rw [same]
    exact ⟨b,first,hb.sub fun _ _ k => nomatch k⟩

/-! ## Reading the result back -/

section Readback

/-- `Proposal::status` holds the status of the filter outcome. -/
theorem resultStatus
    (hm : ∀ l, resultWrites draw work result l → M l = resultMem draw work a x y p q e result l) :
    draw.initialized M 4 drawStatus (statusOf (FP.code result)) :=
  Buffer.readImage (f := fun _ => statusOf (FP.code result)) (status_lt result)
    fun l k => (hm l (.inl k)).trans (resultMem_status k)

/-- On an undecided outcome the memory agrees with the saved request, as the
readback lemmas of `Save` require. -/
theorem resultSaved (hd : draw.slot ≠ work.slot)
    (hm : ∀ l, resultWrites draw work none l → M l = resultMem draw work a x y p q e none l)
    (l : Loc) (k : Save.writes work l) : M l = Save.final work a x y p q e l :=
  (hm l (.inr ⟨rfl,k⟩)).trans (resultMem_save hd k)

end Readback

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
